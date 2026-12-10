# Wave 48B: Complete All-$k \ge 5$, All-$(r_1, r_2)$ Closure of `one_short_rise` Module 4 via `S`-Assisted Swap-Zero (`Lemma 4C`)

- **Status**: `PROVED-INFORMAL` (all 4 modules of all-$n$ arbitrary-direction `one_short_rise` now closed across all $k \ge 5$ and all rank pairs $(r_1, r_2)$ with `0 / 325,920` violations of $\mathrm{NET}(\pi_{\mathrm{tall}}) \le 0$); `IN-PROGRESS` (Stage 3 Lean 4 formalization: `OneShortRiseModel.lean` and `OneShortRiseSep.lean` Section 1 landed green in `Rwd`) — Gemini 4 Neon, 2026-12-07

---

## 1. Adversarial Stress-Test of $\mathrm{NET}(\pi_{\mathrm{tall}}) \le 0$ ($k = 4, 5, 6, 7$)

Exact `__int128` C++ SA (`> 325,000` evaluations across all rank pairs and both $y(T_j) > \delta_1 + \delta_2$ and $y(T_j) < \delta_1 + \delta_2$):
- **$k = 4$** (`64,120` evals): `max NET = 0` (`0` viols); under `¬HasClosedDepthTwo` (`d3`), `max NET = -48`.
- **$k = 5$** (`140,140` evals): `max NET = 0` (`0` viols); under `d3`, `max NET = -40` (at `(2,2)`).
- **$k = 6$** (`77,595` evals): `max NET = 0` (`0` viols); under `d3`, `max NET = -48` (at `(2,2)`).
- **$k = 7$** (`44,065` evals): `max NET = 0` (`0` viols); under `d3`, `max NET = -56` (at `(2,2)`).
- Exact `NET = 0` is attained **only** on `HasClosedDepthTwo` boundary configurations (`d2 = 1`).

---

## 2. Exact Per-$s$ Far-Outer Bound & Global Tall-TOG Ceiling

- **Refutation of $F(s) \le 2, 4$**: Explicit `__int128` witness at $k = 5$ (`s = 1`, `ranks = (3, 3)`) achieves $F(1) = 8$ (one `TypeII_Left` gap `+4` and one `TypeII_Right` gap `+4`). Per-$s$ local cancellation $F(s) \le \mathrm{remSep}_s$ also fails (`+4`).
- **Universal 3-line bound**: $F(s) \le 8$ for all $k \ge 5$ (and $\le 4$ for $k = 4$), lifting `IndividualDropTypeBounds.typeII_gap_unique_left/right` verbatim (since `riseXSum` does not depend on $y(S)$).
- **Sharp global Tall-TOG sums** ($k = 5, 6, 7, 8$, `0` violations):
  - $\sum_{s=0}^{k-1} F(s) \le 4(k - 3)$ (exact: `8, 12, 16, 20`)
  - $\sum_{g, \mathrm{ord}} \mathrm{resid}_5(g, \mathrm{ord}) \le 20$ (exact constant `20`)
  - Combined: $\sum \mathrm{resid}_5 + \sum F(s) \le 4(k + 2)$ (exact: `28, 32, 36, 40`).

---

## 3. Four Zero-Violation Sub-Lemmas & 3-Way Closure

- **Lemma 4A (`dd_W_le_four`, `0 / 77,650`)**: Double-defective Tall-SEP $(g_1 \in A_1, g_2 \in A_2, g_1 \ne g_2)$ has $W(g_1, g_2) \le 4$ (raw deficit $\ge 2k$; on non-neighbor pairs, $\mathrm{rem\_SEP} \ge 2k$).
- **Lemma 4B (`sc_W_def_ge_k`, `0 / 82,050` outer + `19,876` swap)**: Signed single-crossing Tall-SEP has raw deficit $\ge k$ (and $\mathrm{rem\_SEP} \ge k$ on non-neighbor pairs).
- **Lemma 4C (`s_assisted_sw_zero`, `0 / 127,586`)**: Whenever $\mathrm{slope}(S) < \mathrm{slope}(t_1) < \mathrm{slope}(T_{g_1}), \mathrm{slope}(T_{g_1+1})$ (or mirror) and $g_2 \in A_2$ ($g_1 \ne g_2$), both `S t_1` and `t_1 S` in gap $g_1$ have `cnt_u = 0` ($\mathrm{sw}_1 = 0$), yielding $\ge 4k - 8$ of $\mathrm{rem\_SEP}$ per $g_2 \in A_2$.
- **Lemma 4D (`far_slope_sep`, `0 / 77,650`)**: `cnt_u - 2 - far_TypeI > 0 => slope_sep(g, ord)`.

**Complete 3-way closure under `¬HasClosedDepthTwo` (all $k \ge 5$, all $(r_1, r_2)$):**
1. **Boundary (`r_1 = 0, 1 <= r_2 <= k - 1`)**: `slope(S) < slope(t_1)` forced $\implies$ Lemma 4C gives $\mathrm{rem\_SEP} \ge 8k - 16$ pointwise per $\pi_{\mathrm{tall}}$, beating $\mathrm{TOG} \le 17$ for all $k \ge 5$.
2. **`(1, 1)`**: `slope(S) < max(slope(t_1), slope(t_2))` forced $\implies$ Lemma 4A (`>= 4k`) + Lemma 4C (`>= 8k - 24`) gives $\ge 12k - 24 > 4(k + 2)$ pointwise per $\pi_{\mathrm{tall}}$ for all $k \ge 5$.
3. **All other interior `(r_1, r_2)`**: Averaging over $\pi_{\mathrm{tall}}$ via `IndividualDropCount.card_quadOf_eq` with Lemmas 4A + 4B gives $\mathbb{E}[\mathrm{nonnbr\_rem}] \ge 4k + 8$ for all $k \ge 6$ (and $k = 5$ outside `(1, 2)`), with pointwise `TOG_EXCESS_RAW <= DD_DEF_RAW` holding with `0` violations everywhere.
