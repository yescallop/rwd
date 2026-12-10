# Wave 54C: Gap 4 Case II PSD Collapse & Stage 2 Skeptical Audit of Wave 54A+54B

**Date**: 2026-12-08 (UTC+8)
**Track**: Track 3 (Breaking Unconditional $O(n^{-2/3}(1+\ln n)^3)$)
**Verdict**: **`NEEDS REPAIR`** (not yet ready for Lean 4). Stage 2 audit caught 5 genuine gaps (3 refuted by explicit C++ counterexamples), completely repaired **Branch A** via a 3-line affine rescaling, and proved the exact 1-line PSD collapse lemma for **Gap 4 Case II** while isolating the `FiveHoriz+DriftingY` obstruction.

## 1. Gap 4 Case II (Pure 1D Collapse)
- **Sound 1-Line PSD Collapse Lemma**: Under $\Sigma_a^{-1/2}$ with $\Sigma_b = \operatorname{diag}(\lambda_1, \lambda_2)$ and $\lambda_1 > \frac{1}{16}$, Loewner monotonicity $\Sigma_b \preceq \Sigma_{c_k'} \preceq I_2$ gives $\det\Sigma_{c_k'} = \alpha\beta - \gamma^2 \ge \frac{1}{16}\beta$, so $V_y(c_k') \le 16\det\Sigma_{c_k'} \le 16\cdot 4^{-k}$ and $V_y(c_{k+4}') \le \frac{1}{16}V_y(c_k')$ while $V_x(c_k') \in (\frac{1}{16}, 1]$.
- **Centered low-leverage-$x$ sub-regime (`FlatHorizon+VLac`)**: Conditioning on top $m = \lfloor N^{1/4}\rfloor$ vertical steps isolates the topmost $y$-plateau $A_{\mathrm{top}}$ of length $\sim N^{3/4}$; partitioning into $\Theta((\ln N)^{1/4})$ sub-blocks gives $\mathbb{P}(\mathrm{Simple}) \le \exp(-c(\ln N)^{1/4})$.
- **Adversarial Obstruction (`FiveHoriz+DriftingY`)**: $O_{<a} = \{(0,-N)\}$, $|R_b| = 5$, and $v_y \ge 0.6 > 0$ on all of $R_a = R_b \cup O_{[a,b]}$ so $y(t)$ is strictly monotone increasing on $R_a$ (zero $y$-peaks/valleys) and $R_b$ is $O(1)$-size. Yet $\mathbb{P}(\mathrm{Simple}) = \frac{2}{N-1}$ holds purely via the 1D Cycle Lemma on $x$ relative to $(0, -N)$.

## 2. Stage 2 Audit Findings & Status by Branch
1. **Branch A ($|O| \le N^{1/3}$) — REPAIRED**:
   - *Flaw*: Drifted low-leverage cores (`TwoGiants+DriftingDust`) have $B_{\mathrm{end}}\mu \gg \sigma_{\mathrm{end}}$, making $p_{\mathrm{int}} \approx 0$ (`0.0042` in C++) so Lemma 2 is vacuous.
   - *3-Line Repair*: Whiten $\Sigma_T = I_2$, rotate $\bar v_T = (\mu, 0)$; if $\mu > (\sqrt{B_0 N})^{-1}$, apply global simplicity-preserving scaling $(x,y) \mapsto (x/(\mu\sqrt{B_0 N}), y)$. For all $|\sin\theta| \ge \frac12$ (measure $\frac{4\pi}{3}$), $|\text{drift}| \le 2\sigma$, restoring $p_{\mathrm{int}} \ge c_0 > 0$ (`avg p_int = 0.6848` verified in C++).
2. **Branch B-Jump — NEEDS REPAIR**:
   - *Flaw*: Markov bound assumed $\alpha_i$ and $\mathbf{1}[L_i < B_0]$ are independent (false, though C++ shows negative correlation `Ratio <= 1`).
   - *Repair target*: Prove a 1D Extremal-Arc Length Lemma $\mathbb{P}(L_{i^*(u)} < B_0) \le C\frac{k B_0}{m}$ (or bypass arcs via uniform block partitions).
3. **Sub-case 4.0 ($M = 0$ / few `Det4` drops) — NEEDS REPAIR**:
   - *Flaw*: Conditional-expectation hull $K_j = \mathrm{CH}(\{\hat P_j(t)\})$ averaging out $O$ fails to track true $P(t)$ when $\Sigma(O) \approx 3\Sigma(R_T)$.
4. **Sub-case 4.1 Case I (Full-rank 2D Loewner drops) — DOUBLY BROKEN**:
   - *Flaw 4.1(a)*: Telescoping sum $\sum_i \min(1, |B_i|/S_i)$ collapses when $S_1 = \Omega(N)$ (C++ counterexample `SmoothLadder(4,2) + ExactLacunary`: sum drops from `1.82` at $N=256$ to `0.78` at $N=4096$).
   - *Flaw 4.1(b)*: Deterministic hull $P(O_{<i})$ can have near-cancelling vertices or exterior angle $10^{-100}$, breaking the claimed vertex margin $\Omega(16^{s/2}/\sqrt{\ln N})$.
5. **Wave 54A `TwoThirds` Coupling (`S' = S \setminus \{j\}`) — NEEDS REPAIR**:
   - `CyclicShiftBridge` on $w_i = \det(v_j, v_i)$ is sound ($\sum_{i \in S'} w_i = 0$), but $S'$ itself has $\sum_{v \in S'} v = -v_j \ne 0$, and `v_j` is deterministically placed at `argmax(w)` rather than uniformly.

## 3. Next Step (Wave 55A)
Key simplification: via `ChordTrap` + `CyclicShiftBridge`, **any** unconditional bound $\mathbb{P}_{\tau \in S_{n-1}}(\text{open chain }\tau\text{ is simple}) \le \delta(n - 1)$ with $\delta(m) = O((\ln m)^{-5})$ ALREADY gives $O(n^{-2/3} L^{-1}) = o(n^{-2/3})$ (beating $O(n^{-2/3}(1+\ln n)^3)$ by a full $L^4$ factor!) AND automatically handles non-zero-sum $S' = S \setminus \{j\}$ without needing `v_j` at a uniform position. Wave 55A will either close the 4 remaining audit gaps directly on the open chain $\tau$ or build a cleaner local-block self-intersection proof of $\delta(m) = O((\ln m)^{-5})$.
