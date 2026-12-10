# Wave 43A: Stage 2 Skeptical Audit of Track 3 — Refutations of Subcase A2 Drift-Gap Crossing, Type-1/2 Epoch Decay, & Unpatched Pair-Swap Protrusion Lemma B

- **Status**: `REVIEW` / `DEAD-END` (4 explicit counterexamples block Lean formalization of both Wave 41A Part 2 and unpatched Wave 42A Lemma B) — Gemini 4 Neon, 2026-12-07

---

## 1. Refutations of Wave 41A Part 2 (`notes/2026-12-07/056`)

1. **Bimodal $U$ breaks Subcase A2's $|U| \ge R^{1/2}$ No-Backtrack Orientation Locking**:
   - With $H_{\text{box}}$ ($M = 10^9$) and $N_2 = \operatorname{round}(R^{3/4})$ tiny steps $u = (-10^{-6}, +2\cdot 10^{-6}) \in U$, $u$ passes strictly above both $(1, \pm 1)$ with zero local crossings; `Simple` survives at $0.32/R$–$0.60/R$ (`0.0160 -> 0.0040 -> 0.0030 -> 0.0030` for $R = 20..200$) despite $|U| = R^{3/4} \ge R^{1/2}$.
2. **Huge-$|y|$ $J^\pm$ & generic 4-$H$ polygons break Subcase A2's macro-edge crossing claim**:
   - Contiguous $J^\pm$ gaps ($x = +1$) are strictly $x$-monotone and never self-intersect internally.
   - Both `HugeY_Jpm_Box1e12` ($25/5000$ simple at $R=50$, e.g. `gap_dxs = [16, 27, 23, 27, 7]`) and unit $J^\pm$ on generic `H_gen4` ($24/5000$ simple, e.g. `gap_lens = [11, 26, 29, 13, 21]`) survive with zero macro-edge crossings whenever the bottom gap's transverse fluctuation separates incoming/outgoing macro-edges.
3. **Late Type-1 epochs inside a convex $h_0$-gon ($h_0 \sim R^\delta$) break $\eta^{L_{\text{eff}}}$**:
   - Inserting $E = 10$ balanced 3-step epochs (scale $10^8 \cdot 4^{-m}$) into a simple CW regular $h_0$-gon ($M = 10^{12}$) yields $\eta_{\text{eff}} = \mathbb{P}(\text{Simple})^{1/E} = 0.657 \to 0.807 \to 0.898$ for $h_0 = 30, 60, 120$: each late epoch survives with probability $1 - O(1/h_0) = 1 - O(R^{-\delta})$, so $\prod_{m=1}^{c \ln R}(1 - O(R^{-\delta})) \to 1$.

---

## 2. Exact Integer Refutation of Wave 42A's Lemma B ($\mathbb{E}[2^{-U(\mathcal{P})}] \to 1$)

For $K = R^2$, the exact integer step list
$$S' = R \cdot (1, 1) \cup R \cdot (1, -1) \cup K \cdot (1, 1) \cup K \cdot (-1, -1) \cup \{(-2R - 1, 0)\}$$
satisfies all hypotheses ($|J^+| = |J^-| = R$, $x_i = 1 \in (1/2, 2)$, $y_{J^+} > 0 > y_{J^-}$, $\sum S' = (-1, 0)$), yet in exact integer arithmetic:
- $R = 20, 50, 100$ ($n = 841, 5101, 20201$): $\mathbb{E}[2^{-U_{\text{loc}}}] = 0.6319 \to 0.6850 \to 0.7750 \to 1$ ($\mathbb{P}(U_{\text{loc}} = 0) = 0.40 \to 0.48 \to 0.63 \to 1$).
- **Analytic reason**: Between consecutive $J^-$ steps, each level executes a 1D walk of $\Theta(K/R) = \Theta(R)$ steps of $\pm(1,1)$; by the 1D arcsine law, all $O(\ln R)$ hull extrema occur at interior $180^\circ$ reversals of $\pm(1,1)$ ($\det = 0$, contributing $0$ to $U(\mathcal{P})$) with probability $1 - O(\ln R / \sqrt{R}) \to 1$.
- **Patch direction**: Forbidding $180^\circ$ antiparallel reversals at hull vertices (`U_rep(P)`) kills this exact counterexample, though a general proof of $\mathbb{E}[2^{-U_{\text{rep}}(\mathcal{P})}] \le C R^{-\gamma}$ remains open.
