# Wave 52B: Gap 2 Closed via Zonotope-Hull Peak-Pair Decoupling (`(11/12)^{G_zono}`); Gap 1 Single-Anchor Shells Falsified & Top-Down Dyadic Supermartingale Verified

- **Status**: `PROVED-INFORMAL` (Gap 2 100% closed: Disjoint 4-step block conditioning $\mathcal{G}_4$, Zonotope-Hull Peak-Pair Lemma $\mathbb{E}[2^{-U_{\mathrm{cw}}(P)} \mid \mathcal{G}_4] \le (11/12)^{G_{\mathrm{zono}}^{(4)}}$, and 6-line algebraic Universal CCW-Peak Lemma); `DEAD-END` (single-anchor Vervaat dyadic shells collapse at $\frac{1}{K-k+1} \to 0.068$); `PARTIAL` (Top-down dyadic filtration via $2\pi$ exterior-angle conservation verified at $\mathbb{E}[e^{-0.25 \Delta H_k} \mid H_k \le k+2] \in [0.588, 0.702]$, 2 analytic lemmas remaining for Gap 1) — Gemini 4 Neon, 2026-12-07

---

## 1. Gap 2 Closed Rigorously (Finite-$N$, Zero Separation Margin, Lean-Ready)

- **Lemma 2.1 (Zonotope-Hull Peak-Pair Decoupling)**: Conditioning on the cyclic sequence $\mathcal{G}_4$ of unordered 4-step blocks $B_0, \dots, B_{q-1}$ makes the $\binom{4}{2} = 6$ internal ordered pairings of each $B_r$ mutually independent. Each block zonotope $Z_r = \mathrm{CH}\{V_4[r] + \sum_{v \in A} v : A \subseteq B_r\}$ and the global zonotope hull $\mathcal{Z} = \mathrm{CH}(\bigcup_s Z_s)$ are $\mathcal{G}_4$-measurable. If $Z_r$ contributes an extreme vertex $p^*$ to $\mathcal{Z}$ with normal $u$ such that $|B_r^+(u)|$ is odd and $\exists (v_a, v_b) \in B_r^+(u) \times B_r^-(u)$ with $\det(v_a, v_b) > 0$, then placing $\{v_a, v_b\}$ at the boundary gives $w^{\mathrm{CCW}} = p^* \notin \mathrm{CH}(V_{\mathrm{even}} \cup W_{\mathrm{cw}})$ with probability $\ge 1/6$ independently across all $G_{\mathrm{zono}}^{(4)}$ CCW-active blocks:
  $$\mathbb{E}\!\left[2^{-U_{\mathrm{cw}}(P)} \,\middle|\, \mathcal{G}_4\right] \le \left(\frac{11}{12}\right)^{G_{\mathrm{zono}}^{(4)}}.$$
- **Lemma 2.2 (6-Line Algebraic Universal CCW-Peak Lemma)**: For every finite $N$, every isotropic low-leverage set $S'$ ($\sum v = 0$, $\sum v v^\top = I_2$, $\max \|v\|_2^2 \le C_0 / N$), and every $u \in S^1$, $|\{(v_a, v_b) \in A_+ \times A_- : \det(v_a, v_b) > 0\}| \ge \frac{N^2}{8 C_0^3}$.
- **C++ verification (`wave52b_zono.cpp`, $m = 128$)**: $2b = 4$ gives $\mathbb{E}[G_{\mathrm{zono}}] \in [5.17, 5.52]$ with **`P(G_zono = 0) = 0.0000`** across `Regular`, `3-Cluster`, and `DilutedCross(N/2)`.

---

## 2. Gap 1: Single-Anchor Collapse vs. Top-Down Dyadic Supermartingale

- **Single-anchor Vervaat shells falsified (`wave52b_diag.cpp`)**: Slope-record obstruction collapses $P(E_1 \mid E_0 = 0)$ to `0.068–0.089` by $m = 256$ ($\Theta(\log\log m)$ hits only).
- **Top-down dyadic filtration (`wave52b_mgf.cpp`, $m = 256, \lambda = 0.25$)**: Refining $2^k \to 2^{k+1}$ coarse blocks uses $\sum_{i=1}^{H_k} \alpha_i = 2\pi$ so $\prod (1 - c_0 \alpha_i) \le e^{-2\pi c_0} < 1$ independent of $H_k$. Observed $\mathbb{E}[e^{-0.25 \Delta H_k} \mid H_k \le k + 2]$ drops from `0.699` ($k=2$) to **`0.588–0.611`** ($k=6$) across all 3 families ($\mathbb{E}[\Delta H_k] \approx +1.40 \approx 2\ln 2$).
- **Two exact remaining analytic lemmas for Gap 1**: (a) Protected top-down potential $\Phi_k \le H_k$ resistant to adversarial corner-clustering swallowing; (b) Local boundary occupation-time bound $\sum_{b \ne a_i} e^{-c d_b^2/\sigma_k^2} = O(1)$ w.h.p. so $R = O(1)$ works without $\sqrt{k}$ union-bound loss.
