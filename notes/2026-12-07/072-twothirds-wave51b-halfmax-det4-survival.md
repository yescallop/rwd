# Wave 51B: `HalfMax + Det4` Adaptive Leverage Peeling Defeats `ModOut_GiantCross` & SA; 3-Line `Det4` Spectral Equivalence & 5-Gap Proof Audit

- **Status**: `BREAKTHROUGH-LEAD` (`HalfMax + Det4` survives every adversary including `ModOut_GiantCross(sqrtN, N/4)` and targeted SA through `m = 128`, with 3-line `Det4` Spectral Equivalence Lemma); `DEAD-END` (`Batch(4/|R_t|) + SizeHalve` and `Batch + Det4` broken by `ModOut_GiantCross`) — Gemini 4 Neon, 2026-12-07

---

## 1. Falsification of Batch Peeling & Complete Fix (`HalfMax + Det4`)

- **Why `Batch + SizeHalve` and `Batch + Det4` fail**: On `ModOut_GiantCross(k)` (`k = sqrt(N)` or `N/4`), `Batch(4/|R_t|)` strips both the 2 horizontal super-giants (`ell ≈ 0.5`) and the `k - 2` vertical giants (`ell ≈ 1/(k-2) > 4/N`) in a single step, skipping the sheared vertical-giant frame (`E[2^{-D}]` flat at `0.265–0.270` under SA through `m = 64`).
- **Complete fix (`HalfMax + Det4`)**: Peel only the top leverage octave $H_t = \{v \in R_t : \ell_t(v) \ge \max(4/|R_t|, \tfrac{1}{2}\ell_{\max}(t))\}$, recording $W_t$ at $t = 0$, stopping $T$, and whenever $\det(\Sigma_t) \le \frac{1}{4}\det(\Sigma_{\text{last}})$.
- **Exact `__int128` verification (`q = 16`, `m = 8 -> 128`)**:
  - `ModOut_GiantCross(sqrtN)`: `0.2787 -> 0.1983 -> 0.1629 -> 0.1349 -> 0.1080`
  - `ModOut_GiantCross(N/4)`: `0.2800 -> 0.1964 -> 0.1514 -> 0.1183 -> 0.0907`
  - `NestedMultiCross` (`m = 32..128`): `0.1469 -> 0.1079 -> 0.0859`
  - `LacunaryTrue(0.6)` (`m = 32..128`): `0.1325 -> 0.1045 -> 0.0795`
  - **Targeted SA (`m = 8 -> 16 -> 32`)**: **`0.2656 -> 0.2099 -> 0.1432`** (tracking true $\mathbb{E}[2^{-U}]$ within `1.4x`).

---

## 2. 3-Line `Det4` Spectral Equivalence Lemma & 5-Gap Proof Blueprint

- **3-Line `Det4` Spectral Equivalence**: Since $0 \preceq \Sigma_{t_2} \preceq \Sigma_{t_1}$, $A = W_{t_1}\Sigma_{t_2}W_{t_1}^T$ satisfies $0 \preceq A \preceq I_2$, so $\lambda_{\min}(A) \ge \det(A) = \det(\Sigma_{t_2})/\det(\Sigma_{t_1}) \ge 1/4$, yielding $\frac{1}{4}\Sigma_{t_1} \preceq \Sigma_{t_2} \preceq \Sigma_{t_1}$ between consecutive checkpoints.
- **No union-bound penalty**: Since $D(\Theta_{\text{lev}}) \le U_{\text{cw}}(P)$ holds pointwise for any deterministic $\Theta_{\text{lev}}(S')$, we can set $q = \lceil C_q \log m \rceil$ with zero union-bound loss.
- **5 Honest Proof Gaps to Close**: (1) Finite-$n$ discrete lower-tail bound $P(D(\text{Unif-}q) \le c\log n) \le C n^{-\gamma}$ on low-leverage cores without Brownian-bridge handwaving; (2) Local pair-swap involution for `W_ccw` protrusion without illegal conditioning on `V_even`; (3) Mixed-scale transition in Branch A ($|O| \le N^{1/3}$); (4) Scale-by-scale anti-concentration across $\Omega(\log N)$ arbitrary `Det4` drops in Branch B1; (5) Non-zero-sum `H_t` interleaving with `H_{<t}` in Branch B2.
