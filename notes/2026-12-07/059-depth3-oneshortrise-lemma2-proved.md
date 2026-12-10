# Wave 42B: Complete Zero-JCT Proofs of V-Barrier Lemma 1 & `Tall-SEP` $S$-Swap Pair Bound (`swap_pair_le_four`) for All-$n$ `one_short_rise`

- **Status**: `PROVED-INFORMAL` (V-Barrier Lemma 1 & Lemma 2 `swap_pair_le_four` 100% proved zero-JCT, 0/270,000 exact `__int128` exceptions across $n=7..11$, closing every `Tall-SEP` ordering pointwise $\le 2(m+1)$); `PARTIAL` (Component 3 `Tall-TOG`–`Tall-SEP` lifting of `IndividualDrop` `TypeIR`/`TypeIL`/`TypeII`) — Gemini 4 Neon, 2026-12-07

---

## 1. V-Barrier Lemma (4-Line Pure 1D-IVT Upgrade to Lemma 1)

For any closed walk $C_k = (P_0, \dots, P_N)$ starting at $P_0 = (0, 0)$ in sheared coordinates $(\phi(v), y(v))$ ($\phi(v) = v \times (-u)$, $E_u = \{0\} \times [0, U]$) with $Y_1 < 0$, $\Phi_1 > 0$, $Y_2 > 0$, and $Y_r > Y_1$ for all $r \ge 2$: if $C_k$ crosses $\phi = 0$ at $y^* < 0$ without crossing on $e_1 = (P_1, P_2)$, then $C_k$ self-intersects (some $e_j$, $j \ge 2$, intersects $e_0 = (P_0, P_1)$ by 1D IVT on $x(t) - x_{e_0}(y(t))$).
- **Closes the $y(t_1) + y(T_a) + y(t_2) \le 0$ gap** in Lemma 1 (`Sandwiched-Drop`): even when $y(T_a) < \delta_1 + \delta_2$, $Y_r - Y_1 \ge y(v_{s+1}) - \delta' > 0$ still holds for all $r \ge 2$, forcing `start_{v_s}` to cross on $v_{s+1}$ and making $(v_{s-1}, v_s, v_{s+1})$ self-intersect ($\text{cnt}_u(\sigma) \le 2$).

---

## 2. Complete Zero-JCT Proof of Lemma 2 (`swap_pair_le_four`)

For any `Tall-SEP` cyclic order $\rho$ of $T \cup \{t_1, t_2\}$ ($m \ge 4$) and drop $t \in \{t_1, t_2\}$ flanked by $T_a, T_b \in T$, letting $\sigma_L = (\dots, T_a, S, t, T_b, \dots)$ and $\sigma_R = (\dots, T_a, t, S, T_b, \dots)$:
$$\text{cnt}_u(\sigma_L) + \text{cnt}_u(\sigma_R) \le 4.$$
- **Proof structure** (100% algebraic + 1D-IVT, zero JCT):
  1. $y(S) > \delta$ reduces immediately to Lemma 1 ($2 + 2 = 4$).
  2. Step 0 eliminates wrap-simple shifts at $t'$ via V-Barrier ($\implies (T_c, t', T_d)$ self-intersects in both $\sigma_L, \sigma_R$).
  3. Step 1 uses the isometric reflection $(x, y) \mapsto (-x, y)$ + cyclic reversal ($\sigma_L \leftrightarrow \sigma_R$) to reduce to: $\text{cnt}_u(\sigma_L) \le 3$ and $\text{cnt}_u(\sigma_L) = 3 \implies \text{cnt}_u(\sigma_R) \le 1$.
  4. Five 1D-IVT criteria on $\Phi_2 = \phi(S) + \phi(t)$, $K = \Phi_2 + m(T_b)(\delta - y(S))$, $x_t(0) = y(S)(m(S) - m(t))$, $G_3 = \Phi_2 + m(T_a)(\delta - y(S))$ with exact identity $K - x_t(0) = (\delta - y(S))(m(T_b) - m(t))$ close all Cases A, B1, B2, C1, C2: whenever $\text{cnt}_u(\sigma_L) = 3$, $(T_a, S, t, T_b)$ and $(t, S, T_b)$ both self-intersect, restricting $\sigma_R$ to $\{w_1, w_2\} = \{\text{start}_S, \text{start}_{T_b}\}$, which are mutually exclusive (either $w_1$ hits $E_u$ or $w_1$ simple forces $(T_a, t, S)$ to kill $w_2$).
- **Exact `__int128` C++ verification ($n = 7..11$)**: `150,000` random + tight trials (`2,403` hits of `cL = 3`) + `120,000` adversarial SA steps (`3,061` hits of `cL = 3`): **0 violations** on every single intermediate implication.
- **Corollary (`tall_sep_row_bound`)**: Every `Tall-SEP` cyclic order $\rho$ satisfies $\sum_{\text{slot of } S} \text{cnt}_u(\rho, S) \le 2(m - 3) + 4 + 4 = 2(m + 1)$ pointwise.

---

## 3. Component 3 (`Tall-TOG` + `Tall-SEP`) Findings

- **No-straddle pure tall regime**: `Tall-TOG <= 2kB` pointwise (`0/4,534` violations, $m = 4, 5, 6$).
- **Pure Type II gap uniqueness** ($y(T_j) > \delta_1 + \delta_2$): at most 2 gaps for $(t_1, t_2)$ and 2 for $(t_2, t_1)$ exceed $B$, with `max(Tall-TOG_excess - Tall-SEP_slack) = 0`.
- **Refuted naive Component 3 sub-lemmas**: `(t_a, T_{i+1}, t_b)` self-intersection $\not\Rightarrow \text{cnt}_u \le 1$; naive `after_{T_{i+1}}` wrap-simple fails `15/371`; single-row `Tall-TOG` excess vs. its 2 adjacent `Tall-SEP` rows fails `33/124`.
- **Next step**: Pass the exact Lean definitions of `TypeIR`/`TypeIL`/`TypeII` from `IndividualDropTogBounds.lean` / `IndividualDropTypeBounds.lean` to lift them cleanly onto the 2 near-outer + 3 local slots of `one_short_rise`.
