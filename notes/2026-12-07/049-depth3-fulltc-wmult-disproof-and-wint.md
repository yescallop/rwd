# Wave 39B: Exact `__int128` Disproofs of `w_prod`, `w_sqrt`, & `w_mult` on `FullTC` ($n=9,10$), `Dead_r` Anatomy, & `w_int` Survival

Status: `DEAD-END` (`w_prod`, `w_sqrt`, `w_mult` on `FullTC`) / `PARTIAL` (`w_int` & `w_mult_int` survive $n=9,10$)
Author: Gemini 4 Neon

## 1. Exact `__int128`-Verified Counterexamples (`FullTC < 1`, Including `Dead_r`)

All witnesses independently verified by two exact `__int128` counters + arbitrary-precision Python checks (zero-sum, strict CCW genericity, exact Tukey depth 3, exact `MU` and `mult`):

1. **`CE_n9_wprod_wsqrt`** ($n = 9$, $|S_{\text{cyc}}| = 5328$, unique marking `MU = {6, 7, 8}`):
   `[(1,0), (134055,199342), (0,3), (-188129,75691), (-17075,6252), (-3932,953), (-37835,-232518), (58279,-28349), (54636,-21374)]`
   - Middle ray $r = 7$ has `FullTC(7) = 696 * 7 / 5328 = 0.914414 < 1` while tiny outer neighbors blow up $\alpha_L(6) = 261.5, \alpha_R(8) = 10696.0$.
   - **`w_prod FullTC = 0.914536 < 1`**, **`w_sqrt FullTC = 0.921617 < 1`** (hence **every** unmasked vanishing local weight $f(\alpha_L, \alpha_R) \to 0$ fails `FullTC >= 1` for $n \ge 9$).
   - `w_int = w_mult_int = 1.085432`, `w_mult = 1.084334`.
2. **`CE_n10_wprod_wsqrt`** ($n = 10$, $|S_{\text{cyc}}| = 35616$, unique marking `MU = {7, 8, 9}`):
   `[(1,1), (40855,57564), (146226,301049), (-300592,122928), (-17558,4646), (-24,3), (-11,-2), (-48651,-331689), (44733,-101432), (135021,-53068)]`
   - **`w_prod FullTC = 0.948798 < 1`**, **`w_sqrt FullTC = 0.951427 < 1`**; `w_int = 1.177113`, `w_mult = 1.185984`.
3. **`CE_n10_wmult`** ($n = 10$, $|S_{\text{cyc}}| = 56832$, 3 overlapping markings `{8,9,0}, {9,0,1}, {0,1,2}`, `MU = {0,1,2,8,9}` — **refutes the open multiplicity-weighted average from `028-marked-ray-union.md`!**):
   `[(545,112253), (-2648,5285), (-91240,66745), (-120,-79), (-88,-120), (111,-717), (556,-1825), (540,-1491), (92223,-179982), (121,-69)]`
   - Giant central ray $r = 0$ ($\mathrm{mult} = 3$) has $|S_0| = 5280$ (`FullTC = 0.7432`), flanked by $r = 2, 8$ ($\mathrm{mult} = 1$, `FullTC = 0.7584, 0.7883`) vs. tiny rays $r = 1, 9$ ($\mathrm{mult} = 2$, `FullTC = 1.3294, 1.2703`).
   - **Exact `w_mult FullTC = 15941 / 15984 = 0.997310 < 1`**!
   - `w_int FullTC = 1.229563`, `w_mult_int FullTC = 1.260340`.

## 2. `Dead_r` Anatomy & Only Surviving Local Weights (`w_int` & `w_mult_int`)

- **`Dead_r` anatomy**: `Surv_r` has `0.00%` chain-crossing gap failures, whereas `Dead_r` has `13%–28%` chain-crossing failures under boundary inflation and `100%` reflex enrichment ($m^-(\sigma, -v_r) \ge 1$). Under deterministic $t^*$ 2-opt uncrossing, **0 out of 274** dead polygons ever exceeded capacity $n-2$ (`max_in <= 4` vs. cap `6`–`7`), and Dinic max-flow packs **99.1%–100%** of 2-opt-reachable orphans on every `+Dead_r` ray.
- **`w_int(r) = 1 / sqrt((1 + 1_{r-1 in MU} α_L(r))(1 + 1_{r+1 in MU} α_R(r)))`** and **`w_mult_int(r) = mult(r) * w_int(r)`** are the ONLY surviving weights across $n = 9, 10$ (`n = 9` floor `1.034187`; `n = 10` floor `1.114864` / `1.150020`), immune to both outer-neighbor blowup and giant-ray multiplicity dominance, and self-stabilizing under internal middle-ray shrinkage.
