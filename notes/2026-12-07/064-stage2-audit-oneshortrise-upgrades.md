# Wave 44B: Stage 2 Skeptical Audit of All-$n$ `one_short_rise` (Modules 2–4) — Module 2 Cleared, `resid_5` Repair, & Exact Rank-Pair Closure Blueprint

- **Status**: `REVIEW` / `PARTIAL` (Module 2 Type I swap-pair charging passed 0/525,000 SA+random checks; `b3_slope_separation` falsified at 0.11% and repaired via 5-slot `resid_5` bundle with 0/109,865 SA violations; exact Module 4 closed-form `DC_na` & 5-line `SSSC` proved; 3 upgrades isolated to close all $k \ge 5$ and all $(r_1, r_2)$) — Gemini 4 Neon, 2026-12-07

---

## 1. Module 2 & Module 3 Audit Results (`>700,000` Exact `__int128` SA + Random Checks)

- **Module 2 (`OneShortRiseTypeI`) — PASS (`0` violations)**:
  - Simultaneous `near_IR(g) + fR_IL(g+1)` on `(tbL, tbR)` and mirror `near_IL(g+1) + fL_IR(g)` on `(taL, taR)`: `0` simultaneous hits and `0` violations across `59,998` random + `465,000` targeted SA steps (impossible by opposite endpoint $\phi$-extremality on shared complementary chain $Q$).
  - Far-outer `far_IR(g) + far_IL(g+1)`: `0` violations.
- **Module 3 (`b3_slope_separation`) — FALSIFIED & REPAIRED (`resid_5`)**:
  - `resid_b3 > 0 => slope_sep` failed on `9/8,157` (`0.11%`) random trials and hit a tight `(0, 0)` counterexample (`k = 5`: `resid_b3 = +2` on all 10 `Tall-TOG` rows with `rem_sep = 0`, balanced by `nearL = nearR = 1`). Also `max(resid_b3) = 5` and `max(near_II) = 3`.
  - **Repair**: 5-slot bundle $\text{resid}_5(\tau_g^{(ab)}) := (\text{nearL}+\text{fL}+\text{br}+\text{fR}+\text{nearR}) - 10 - \text{TypeI}$ satisfies $\text{resid}_5 > 0 \implies \text{slope\_sep}$ with **`0 / 109,865` violations** under heavy adversarial SA across all 5 extreme regimes.

---

## 2. Exact Module 4 Formulas & Three Closure Upgrades

- **Exact Non-Adjacent Double-Crossing Zero (`100%` uncharged)**:
  $$\mathbb{E}[\mathrm{DC}_{\mathrm{na}}] = \frac{8 r_1 (k - r_2)\big((r_2 - 1)(k - r_1 - 1) - (r_2 - r_1)\big)}{k - 1} \qquad (1 \le r_1 \le r_2 \le k - 1).$$
- **5-line `SSSC` proof**: At most 1 gap in $G_1^+$ achieves `cnt_u = 2`, giving deficit $\ge \max(0, |G_1^+| - 1)$ (`0 / 7,680` violations).
- **Four gaps in naive `E[II_fn + loc_b3] <= E[rem_sep]`**: `(0, 1)/(0, k-1)/(0, k)` (`DC = SSSC = 0`, balanced 100% by `rem_tog`), `(1, 1)` (`DC_na = 0`, balanced 100% by the 2 adjacent DC rows), `(1, 2)` asymptotically (`8k + 36 > 8k`), and small $k = 5, 6$.
- **Three exact upgrades (currently being proved & verified)**:
  1. `resid_5` 5-slot bundle (`0/109,865` violations).
  2. Opposite-order `Tall-TOG` pairing $(\tau_g^{(12)}, \tau_g^{(21)})$ (`rem_tog`), cutting `(M, M)`/`(H, M)`/`(L, M)` excess by 3x–4x and closing `r_1 = 0`, `(1, 2)`, and $k = 5, 6$.
  3. Dedicated `(1, 1)` 3-row local bound $W(\tau_{g_L}^{(ab)}) + W(\tau_{g_R}^{(ab)}) + W(\rho_{g_L, g_R}^{(ab)}) \le 6(k + 2)$.
