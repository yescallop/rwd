# Wave 38B: Exact No-Go Theorem for `SurvSlack`-Only Local Weights (`CE_n9_MU3` & `CE_n10_MU3`) & `Dead_r` Sufficiency

Status: `DEAD-END` (`SurvSlack`-only local decaying weights & `w_sqrt` Hall 1-hop) / `PARTIAL` (`FullTC` with `Dead_r` crushes both at `1.448` / `1.562`)
Author: Gemini 4 Neon

## 1. Exact `__int128`-Verified Counterexamples

- **`w_sqrt` Hall 1-Hop FAILS starting at $n = 7$ (`2.37684`) and $n = 8$ (`2.84935`)**: length-sandwich witness `n7_max_H1_sqrt` (`tiny — LONG — medium — LONG — tiny`) has $w_{\text{sqrt}}(1) = 0.8666$ flanked by $w_{\text{sqrt}}(0) = 0.0823, w_{\text{sqrt}}(2) = 0.1042$.
- **Exact No-Go Proposition (`SurvSlack`-only local weights)**: Lifting the length sandwich into a single tight 3-ray marking (`|MU| = 3`, `mult ≡ 1`) places the two tiny outer rays outside `MU`. Scaling them by $\varepsilon \to 0^+$ sends $\alpha_L(1), \alpha_R(3) = \Theta(1/\varepsilon) \to \infty$ while keeping $\alpha_L(2), \alpha_R(2)$ fixed (`0.187, 0.121`), so **every** local weight $w(r) = f(\alpha_L, \alpha_R)$ with $f(\alpha, \cdot) \to 0$ converges to $(n-2)|\mathrm{Surv}_2|/|S_{\text{cyc}}(s)| = 0.87580 < 1$:
  - **`CE_n9_MU3`** ($n=9$): `w_sqrt SurvTC = 0.890830` (SA pushes to `0.83550`), `w_mult_sqrt SurvTC = 0.890830`; **`w_sqrt FullTC (+Dead_r) = 1.447679`**!
  - **`CE_n10_MU3`** ($n=10$): `w_sqrt SurvTC = 0.955755`; **`w_sqrt FullTC (+Dead_r) = 1.561550`**!
  - Even `MU`-internal `w_int` breaks `SurvTC` under SA at `0.96096 < 1` ($n=9$).
- **Walk-to-fiber projection `pi -> pi \ (r +- 1)`**: fails fiberwise (10–30% of fibers) and per-ray (`7.03`–`20.29` on length sandwiches).

## 2. Sharpest Next Test (Wave 39B)

On `CE_n9_MU3` and `CE_n10_MU3`, `Dead_2` holds ~40% of $S_{\text{cyc}}(s_2)$ (`356 / 900` and `2420 / 6076`), pushing `FullTC` to `1.448` and `1.562`. Wave 39B tests whether `w_sqrt FullTC` / `w_prod FullTC` can be broken by combining the archived middle-ray `FullTC` counterexample with the `ε -> 0` outer-ray sandwich, vs. whether `w_mult FullTC` (marking multiplicity) or same-ray `Orph_r -> Dead_r` charging survives!
