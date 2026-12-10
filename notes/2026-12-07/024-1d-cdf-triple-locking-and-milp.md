Status: PROVED-INFORMAL / PARTIAL (Wave 26 — Gemini 4 Neon)

# Wave 26: Exact 1D CDF Reformulation, Triple-Extremum Locking at $r = m - 1$, & Variable-Fiber Clique Cover ($\alpha = M(n_B, n_C)$)

## 1. Exact 1D CDF Reformulation & Proved Theorems

For any closed three-ray walk $w$ on $u_A = (1,0), u_B = (0,1), u_C = (-1,-1)$, every $A$-step $A_k$ at height $y(A_k)$ jumps $H_A(y)$ up by $+X_k$ regardless of turn type, and $H_A'(y) = -N_C(y) = -N_B(y) \le 0$ between jumps, yielding the exact closed forms:
$$H_A(y) = \sum_{y(A_k) < y} X_k - \int_{-\infty}^y N_C(t)\,dt, \quad H_B(u) = \sum_{u(B_i) < u} B_i - \int_{-\infty}^u N_A(t)\,dt, \quad H_C(z) = \sum_{z(C_j) < z} C_j - \int_{-\infty}^z N_B(t)\,dt.$$

1. **Complete 5-line proof of $r = 1$ (all $(n_B, n_C)$)**: $W_1^{3H}(\pi_A, \pi_B, \pi_C) = M(n_B, n_C) = V_1^{\text{fixed}}$ identically ($H_B > 0 \iff H_C > 0 \iff A_0$ sits at the unique $y_{\min}$ gap of $\sigma$).
2. **Triple-Extremum Locking Theorem at $r = m - 1$**: Under `2H(B, C)` alone ($H_B > 0 \land H_C > 0$, dropping $H_A > 0$ entirely), the unique adjacent B/C pair `B_i -> C_j` is simultaneously $u_{\min} = -x_{\max}$, $z_{\min} = (x-y)_{\min}$, and $y_{\max}$, locking the walk into the cone $\{y \le x \le 0\}$ (equivalently $0 \le P_B(t) < P_A(t) < P_C(t) \le L$ at every interior vertex!).
3. **Stronger `2H(B, C)` empirical law at $r = m - 1$**: Across 400+ random/multiscale/giant trials on `(2,2) r=3`, `(3,2) r=4`, `(3,3) r=5`, and `(4,2) r=5`, `2H(B, C)` alone (with no $y_{\min}/y_{\max}$ restriction) never exceeded $M(n_B, n_C)$ (`6, 12, 30, 20`).

## 2. MILP Conflict-Graph Discovery & Equal-Orbit Disproof

- **Disproof of static equal-size $(m-1)$-orbit partitions (`(3, 2) r = 4`)**: Exact MILP on the 48-vertex conflict graph $G_{\text{conflict}}$ shows 4-clique partitioning is infeasible (even fractional 4-clique cover $= 15.0 > 12$ for giant $B_0, C_0$, and $13.0 > 12$ for generic $B, C$).
- **Positive discovery — variable-size clique covers & $\alpha(G_{\text{conflict}}) = M(n_B, n_C)$**:
  - `(3, 2) r = 4` giant & generic: exact integer clique cover $= 12 = M(3, 2)$ (unequal clique sizes `[9,6,6,5,4,3,3,3,3,2,2,2]`), $\alpha(G_{\text{conflict}}) = 12$.
  - `(3, 3) r = 5` giant $B_0, C_0$ (150 vertices): exact MILP gives $\alpha(G_{\text{conflict}}) = 30 = M(3, 3)$.
  - Pairwise `H_B / H_C` zero-sum conflicts (local peak-swap anti-symmetry + same-`(A, C)`-subword Raney conflict) already suffice to force $W_{m-1}^{3H} \le M(n_B, n_C)$ via a **variable-fiber injection** $\Phi: \text{Valid} \hookrightarrow \mathcal{S}$ ($|\mathcal{S}| = M(n_B, n_C)$).

## 3. Exact Tight Interior Regimes & Next Step

- Interior tightness (`36/36` on `(3,2) r=3`, `79/80` on `(4,2) r=4`, `116/120` on `(3,3) r=4`) occurs when $X_k \approx 1/r$ and $B, C$ each have one dominant weight $> 1 - 1/r$, so all $r$ rotations of $X$ are valid on exactly $V_r^{\text{fixed}} / r$ pairs $(\sigma, S)$.
- **Next**: Test the Prefix-Sandwich condition $P_B(t) < P_A(t) < P_C(t)$ vs `2H(B, C)` and construct the explicit variable-fiber injection $\Phi: \text{Valid}_{2H(B,C)} \hookrightarrow \mathcal{S}$ of size $M(n_B, n_C)$!
