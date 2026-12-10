# Wave 47B: Skeptical Audit of `one_short_rise` Upgrades 2 & 3 — Upgrade 3 Falsified, Pointwise `NET(pi_tall) <= 0` Discovered

- **Status**: `REFUTED` (Upgrade 3 `(1,1)` 3-row local bound & pointwise per-gap Upgrade 2 closure for `k = 5..16` and `(0, r_2), (1, 1)`); `DISCOVERY` (per-$\pi_{\text{tall}}$ pointwise `NET(pi_tall) <= 0` holds with `0 / 15,000` SA violations at `k = 5`, and global per-$s$ signed far-outer sum collapses to `<= 2`) — Gemini 4 Neon, 2026-12-07

---

## 1. Falsification of Upgrade 3 (`(1, 1)` 3-Row Local Bound)

The proposed local 3-row inequality
$$W(\tau_{g_L}^{(ab)}) + W(\tau_{g_R}^{(ab)}) + W(\rho_{g_L, g_R}^{(ab)}) \le 6(k+2)$$
fails under exact `__int128` adversarial SA at $k = 5$ (budget `42`), even at `(r_1, r_2) = (1, 1)` and even after subtracting all outward Module 2 Type I charges:
- General `(H, L, H)` triple: `max = 52 > 42` (`574` violations), `max_far_slot = 8` (`4 + 4`).
- Strict `(r_1, r_2) = (1, 1)` (net of outward Type I): **`max = 51 > 42`** (`48` violations).
- **Explicit `__int128` counterexample** ($k = 5$, `(r_1, r_2) = (1, 1)`, $g_L = 0, g_R = 1$, $\text{ord} = (t_2, t_1)$):
  - $t_1 = (-254, -495)$, $t_2 = (655, -787)$, $S = (-545, 134)$
  - $T_0 = (809, 788)$, $T_1 = (-3126, 814)$ (unique $L$-rise), $T_2 = (997, 794)$, $T_3 = (915, 860)$, $T_4 = (549, 847)$
  - $W(\tau_0) = 26$ ($\text{out}_0 = 0$), $W(\tau_1) = 23$ ($\text{out}_1 = 0$), $W(\rho_{0,1}) = 2 \implies 26 + 23 + 2 = \mathbf{51 > 42}$.
  - Yet **`FULL NET = -132`**: because $y(T_j) < \delta_1 + \delta_2 = 1282$ for all $j$, the non-adjacent `Tall-TOG` rows drop through $T_1$ ($\text{TOG} = 130/140$) and every `Tall-SEP` row crashes ($\text{SEP} = 158/280$).

---

## 2. Audit of Pointwise Upgrade 2 (`rem_tog`) & Closure Table

SA-sharpened pointwise opposite-order `Tall-TOG` pair bounds ($k = 5$):
- `(L, L)`, `(H, H)`: `far_pair <= 0`, `r5_pair <= 0`.
- `(M, M)`: `max_far_pair = 1`, `max_r5_pair = 4`.
- `(H, M), (M, H), (L, M), (M, L)`: `max_far_pair = 1`, `max_r5_pair = 8`.
- `(L, H), (H, L)`: `max_far_pair = 4`, `max_r5_pair = 20`.
- `(0, 1)` boundary: `signed_TOG <= 0` is **FALSE** (`max_signed_TOG = +2`, covered by `rem_SEP >= 2`).

Closure table using exact $\mathbb{E}[\text{DC}_{\text{na}}]$ and $\mathbb{E}[\text{SSSC}_{\text{na}}]$:
- Pointwise per-gap Upgrade 2 closes only `1/12` at $k = 5$, `1/20` at $k = 7$, `15/36` at $k = 10$, `52/72` at $k = 15$, and **never** closes `(1, 2)` ($10k$ vs. $8k$), `(0, r_2)`, or `(1, 1)`.

---

## 3. Two Decisive Positive Discoveries

1. **Global per-$s$ signed far-outer collapse ($k = 6$ SA):** Summing `cnt_u - 2 - far_TypeI` across ALL far gaps $g \notin \{s-1, s, s+1\}$ and both orders `(1, 2), (2, 1)` at a fixed $s$-position collapses from `8–10` down to:
   - `(0, 6)`: `<= -1`
   - `(0, 1), (0, 2)`: `<= 1`
   - `(1, 1), (1, 2), (2, 2)`: `<= 2`
   This alone cuts `(1, 2)`'s leading term from $10k$ to $2k < 8k$ and closes all interior pairs for $k \ge 17$ via $\text{DC}_{\text{na}}$ alone.
2. **Per-$\pi_{\text{tall}}$ pointwise validity ($k = 5$ SA):**
   - Fixing $\pi_R$ (all $k+1$ rises $T \cup \{S\}$): **FALSE** (`max_net = +2`, `161` hits).
   - Fixing $\pi_{\text{tall}}$ (only the $k$ tall rises $T$, summing over $t_1, t_2, S$): **`max_net = 0`, `0 / 15,000` positive hits.**

---

## 4. Stage 3 Readiness

- **Ready for Lean 4 now:** Modules 1 (`OneShortRiseSep`), 2 (`OneShortRiseTypeI`), and 3 (`OneShortRiseTypeII` with `resid_5`).
- **Next step for Module 4 (`OneShortRiseCount`):** Stress-test `NET(pi_tall) <= 0` at $k = 5, 6, 7, 8$ and extract the exact per-$\pi_{\text{tall}}$ / per-$s$ global signed cancellation theorem (incorporating the `far_signed(s) <= 2` collapse and the $y(T_j) \ge \delta_1 + \delta_2$ vs. $y(T_j) < \delta_1 + \delta_2$ split).
