# Wave 50A: Exact Proofs of Global Tall-TOG Ceiling (`4(k + 2)`) & `k = 5, (1, 2)/(1, 4)` Closure for All-$n$ `one_short_rise`

- **Status**: `PROVED-INFORMAL` (All 4 modules of all-$n$ arbitrary-direction `one_short_rise` now 100% closed across ALL $k \ge 5$ and ALL rank pairs $(r_1, r_2)$ with `0 / 44,500` SA violations across `k = 5..8`); `IN-PROGRESS` (Stage 3 Lean 4 formalization: `OneShortRiseModel.lean` and `OneShortRiseSep.lean` Sections 1–3 green in `Rwd`) — Gemini 4 Neon, 2026-12-07

---

## 1. Exact Global Tall-TOG Bound (`sum_s F(s) <= 4(k - 3)`, `sum resid_5 <= 20`, Total `<= 4(k + 2)`)

- **Theorem `card_farTypeIILeft_le`** (10-line pure algebraic proof via cyclic tall $x$-sums $X(a, b)$):
  - For fixed $\sigma \in \text{ResOrder } k$, let $S_L := \{(g, s) : s \notin \{g-1, g, g+1\} \land \text{IsTogTypeIILeft}(g, s)\}$.
  - Projection $(g, s) \mapsto s$ is injective by `typeII_gap_unique_left`, and no active $s$ can equal another active gap $g' \in G_L$ (by opposite-sign contradiction on $X(g_1, g_2)$ and $X(g_2, g_1)$).
  - Case split on $r = |G_L|$: $r \le 1 \implies |S_L| \le k - 3$; $r \ge 3 \implies |S_L| \le k - r \le k - 3$; $r = 2 \implies X(g_1, g_2), X(g_2, g_1)$ share the same sign, restricting each $s_i$ to one arc minus an endpoint $\implies |S_L| \le k - 4$. By `reflectX`, $|S_R| \le k - 3$.
- **Paired Neighbor Cancellation (`pair_cancel_inddrop`, `0 / 40,000` viols, `1,620` triggers)**: Whenever both `IIL` and `IIR` are active and a Type II gap hits `cnt = 4` (`need = exc - 2 ∈ {1, 2}`), its adjacent gap $g \pm 1$ (on the side of the valid outer vertex $v_{-1}$ or $v_3$) has deficit $\ge \text{need}$, cutting $8(k - 3)$ in half to $\sum_s F(s) \le 4(k - 3)$.
- **Boundary `r_1 = 0` simplification**: Lemma 4D (`far_slope_sep`) forces $\sum_s F(s) \le 0$, so $\sum \text{resid}_5 \le 20 < 24 \le 8k - 16$ closes all boundary pairs without any separate `<= 17` bound.

---

## 2. 5-Line Closure of `k = 5, (1, 2)` and `(1, 4)` (`adj_dd_rem_ge_two`)

- **Lemma 4A-adj (`adj_dd_rem_ge_two`)**: On every adjacent DD Tall-SEP placement $(g_1, g_2)$ ($g_2 = g_1 \pm 1$), Lemma 4A gives raw deficit $\ge 2k$, and at most $2(k - 1)$ Type I cancellations (from $(g_1, \text{ord}=0)$ and $(g_2, \text{ord}=0)$) can hit $(g_1, g_2)$, leaving $\text{rem\_def}(g_1, g_2) \ge 2k - 2(k - 1) = 2$ disjoint from `nonnbr_rem`.
- **Exact `k = 5` expectation table** (target $4(k + 2) = 28$, all 6 monotone sign patterns):
  - `(1, 2)`: $20 + 5 + 5 = \mathbf{30.00} \ge 28$
  - `(1, 4)`: $20 + 5 + 3 = \mathbf{28.00} \ge 28$
  - `(1, 3)`: $\mathbf{34.67} \ge 28$; `(2, 2)`: $\mathbf{46.00} \ge 28$; `(2, 3)`: $\mathbf{50.00} \ge 28$.
- For all $k \ge 6$ and all interior $(r_1, r_2) \neq (1, 1)$, $\min \mathbb{E}[\text{nonnbr\_rem} + 2 \cdot \#\text{adj\_DD}] \ge 40.80 > 32$.
- **Exact `__int128` SA verification (`wave50a_verify.cpp`, 44,500 evals across `k = 5..8`)**: `0` violations on `IIL <= k-3`, `IIR <= k-3`, `sum_Fs <= 4(k-3)`, `sum_r5 <= 20`, `tot <= 4(k+2)`, and `adj_dd_rem >= 2`.
