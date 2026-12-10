Status: PARTIAL / ADVERSARIAL VERIFICATION (Wave 28A — Gemini 4 Neon)

# Wave 28A: General Planar Depth-3 Marked-Ray Absorption — Zero Counterexamples Through `n = 10` (`R_mult >= 1.0459`, Growing Margins) & Exact Deletion-Fiber Identity

## 1. Exact-Integer Adversarial SA Across `n = 7, 8, 9, 10`
Using exact `__int128` / verified `int64` arithmetic on generic singleton-ray depth-3 planar lists:
- **`R_max >= 1` (existence of winning marked ray)**: **0 counterexamples**, with worst-case margin **growing with $n$**: `1.117021` ($n=7$), `1.174468` ($n=8$), `1.202858` ($n=9$), `1.229196` ($n=10$).
- **`R_mult >= 1` (multiplicity-weighted average)**: **0 counterexamples**, with worst-case margin **growing with $n$**: `1.045918` (`205/196`, $n=7$), `1.060976` ($n=8$), `1.103057` ($n=9$), `1.159849` ($n=10$).
- **All 7 deterministic single-ray rules falsified at $n = 7$**: `min(α_L + α_R)` (`0.9589`), `min max(α_L, α_R)` (`0.9375`), `min(α_L α_R)` (`0.9302`), `min ||v_r||` (`0.9589`, also obstructed by $GL_2$-invariance), `min(α_L + α_R)` over all rays (`0.9551`), `max mult(r)` (`0.8235`), and `min(v_r · n_M)` (`0.8974`).

## 2. Exact Deletion-Fiber Identity (Connecting to `Rwd/Fiber/UniversalDichotomy.lean`)
Partitioning cyclic $(n-1)$-walks $\sigma \in \mathrm{Cyc}(s \setminus \{r\})$ into Surviving ($\sigma \in S_{\text{cyc}}(s_r), f_r(\sigma) > 0$), Born ($\sigma \in S_{\text{cyc}}(s_r), f_r(\sigma) = 0$), and Orphan ($\sigma \notin S_{\text{cyc}}(s_r), f_r(\sigma) > 0$):
$$\Delta(r) := (n - 2)|S_{\text{cyc}}(s_r)| - |S_{\text{cyc}}(s)| = (n - 2)|\text{Born}_r| + \sum_{\sigma \in \text{Surv}_r}\bigl(n - 2 - f_r(\sigma)\bigr) - \sum_{\sigma \in \text{Orph}_r} f_r(\sigma).$$
- Every term in the `Surv_r` sum is $\ge 0$ by our Lean-verified **Universal Planar Fiber Dichotomy** (`Rwd/Fiber/UniversalDichotomy.lean`, $f_r(\sigma) \le n - 2$).
- Losing rays (`α_L, α_R ≫ 1`) force their angular neighbors `L, R` to have tiny absorption coefficients, which exhibit near-zero orphan loss (`Orph = 0` or 100% `f_r = 1`) and huge Fiber Dichotomy slack.
- **Stage 2 Target**: Test **Orphan-to-Neighbor-Slack Charging** for $\sum_r m(r)\Delta(r) \ge 0$.
