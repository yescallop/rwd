# Wave 54B: Closing HalfMax + Det4 Gaps 3–5 & the 2D Loewner Dichotomy

**Date**: 2026-12-08 (UTC+8)
**Track**: Track 3 (Breaking Unconditional $O(n^{-2/3}(1+\ln n)^3)$)
**Status**: Gap 3 (Branch A), Gap 5 (Branch B-Jump / non-zero-sum interleaving), and Gap 4 Case I (full-rank 2D Loewner drops) **CLOSED** with $\exp(-c\sqrt{\ln N}/\ln\ln N)$ (sufficient via Wave 54A's `ChordTrap` coupling to beat $O(n^{-2/3}(1+\ln n)^3)$ by a super-polylogarithmic factor). Single isolated remaining sub-gap: **Gap 4 Case II** (pure 1D vertical collapse `FlatHorizon+VLac`).

## 1. Core Structural Lemmas (Centered `HalfMax + Det4`)

Run centered `HalfMax` peeling on an arbitrary general-position planar step list $S$ of size $N$ ($\sum_{v\in S} v = 0$) with centered covariance $\Sigma_t := \sum_{v\in R_t}(v-\bar v_t)(v-\bar v_t)^\top$ and leverage scores $\ell_t(v) := (v-\bar v_t)^\top \Sigma_t^{-1}(v-\bar v_t)$ ($\sum_{v\in R_t}\ell_t(v) = 2$), peeling $H_t := \{v\in R_t : \ell_t(v) \ge \max(4/|R_t|,\; \frac12\ell_{\max}(t))\}$ until $\max_{v\in R_T}\ell_T(v) \le 4/|R_T|$ or $|R_T|\le 4$. Let $O := \bigsqcup_{t<T} H_t$, $S_t := |O_{<t}|$, and $0 = c_0 < \dots < c_M \le T$ be the `Det4` checkpoints ($\det\Sigma_{c_{k+1}} \le \frac14\det\Sigma_{c_k}$).

1. **Lemma 1 (3-Line Determinant–Size & Checkpoint–Size Bound)**:
   - At every round $t$, $x_t := |H_t|/|R_t| \le \frac12$ and recentering decreases covariance ($\Sigma_{t+1} \preceq \Sigma_t - \Sigma(H_t)$), so
     $$\ln\frac{\det\Sigma_t}{\det\Sigma_{t+1}} \ge -\ln\det(I_2 - A_t) \ge \operatorname{tr}(A_t) \ge 4 x_t \ge \frac{2}{\ln 2}\ln\frac{|R_t|}{|R_{t+1}|}.$$
   - Between consecutive `Det4` checkpoints, $|R_{c_{k+1}-1}| \ge 0.78|R_{c_k}|$ and the final step removes at most half, so $|R_{c_{k+1}}| \ge 0.39|R_{c_k}|$ unconditionally:
     $$|R_T| \ge 0.39^{M+1} N \implies M + 1 \ge 1.06\ln\frac{N}{|R_T|}.$$

2. **Lemma 2 (4-Line Exact Reversal Involution — Eliminates Zero-Sum & Isotropy Assumptions)**:
   - For any finite non-collinear block $B$ of size $m$ and any direction $u \in S^1$ without subset-sum ties, the measure-preserving reversal $\pi \mapsto \pi^{\mathrm{rev}}$ maps $j_{\max}(\pi^{\mathrm{rev}};-u) = m - j_{\max}(\pi;u)$ and flips the boundary pair $(a,b)\mapsto (b,a)$, negating $\det(a,b)$.
   - Hence $p_{\mathrm{CW}}(B,u) + p_{\mathrm{CW}}(B,-u) = p_{\mathrm{int}}(B,u)$ for every $(B,u)$.
   - Consequently $\mathcal{U}_+(R) := \{u \in S^1 : \mathbb{E}_B[p_{\mathrm{CW}}(B,u)] \ge \frac12 \mathbb{E}_B[p_{\mathrm{int}}(B,u)]\}$ satisfies $u\in\mathcal{U}_+ \lor -u\in\mathcal{U}_+$ for all $u\in S^1$, so $\mu(\mathcal{U}_+(R)) \ge \pi$.

## 2. Unified Regime Decomposition ($\rho(N) := \exp(\sqrt{\ln N})$)

- **Gap 3 Closed — Branch A ($|O| \le N^{1/3}$)**:
  Condition on $(I_O, \tau|_{I_O})$; $k = |O|$ steps split $R_T$ into $k$ pure-$R_T$ arcs. $\mathbb{P}(\min_i L_i < N^{1/4}) \le k^2 N^{-3/4} \le N^{-1/12}$. On $\mathcal{E}_{\mathrm{long}}$, freeze all $O$-steps and unordered $B_0$-blocks ($B_0 \approx \frac14 N^{1/4}$) in $K_0$. Dyadic midpoint displacements are invariant to $\bar v_T$; Wave 54A's strided support-defect potential on $\mathcal{U}_+(R_T)$ with trivial union bound ($M = C\sqrt{\ln N}$, $L = \Theta(\ln\ln N)$) + Lemma 2 gives $\mathbb{P}(\mathrm{Simple}) \le N^{-1/12} + C\exp(-c\ln N/\ln\ln N)$.
- **Gap 5 Closed — Branch B-Jump ($\exists\, t \le T$ with $|H_t| \ge \max(\rho(N), S_t\rho(N))$ or $|R_T| \ge \max(\rho(N), S_T\rho(N))$)**:
  Covers `ModOut_GiantCross`, `DriftingDust`, `TwoGiants+DriftingDust`, `GeometricLadder`. Every $v \in R_t$ has $\ell_t(v) \le \frac{4}{\max(1,k)\rho(N)}$. Setting $B_0 = \frac{N}{\max(1,k)\rho(N)^{1/3}}$ and $B_{\mathrm{end}} = \frac{N}{|H_t|}(\ln N)^C$ gives scale ratio $\exp(\Omega(\sqrt{\ln N}))$. By Markov's inequality on the exterior-angle weight $\sum_{i=1}^k \alpha_i \mathbf{1}[L_i < B_0]$, long arcs retain exterior angle $\ge \pi$ with probability $\ge 1 - 2\exp(-\frac13\sqrt{\ln N})$. Applying strided support-defect refinement down to $B_{\mathrm{end}}$ and Lemma 2 gives $\mathbb{P}(\mathrm{Simple}) \le C\exp(-c\sqrt{\ln N}/\ln\ln N)$.
- **Gap 4 — Branch B-NoJump ($T \ge \Omega(\sqrt{\ln N})$)**:
  - **Sub-case 4.0 ($M = 0$ / few `Det4` drops)**: $|R_T| \ge 0.78 N$ and $\Sigma(R_T) \succeq \frac14\Sigma_0$; conditional-expectation hull $K_j = \mathrm{CH}(\{\hat P_j(t)\})$ cancels $P_O(t)$ identically.
  - **Sub-case 4.1 (2D Loewner Dichotomy for $M \ge c\sqrt{\ln N}$)**: Let $r$ be the maximum number of full-rank Loewner drops $\Sigma_{a_{i+1}} \preceq \frac{1}{16}\Sigma_{a_i}$.
    - **Case I ($r \ge \sqrt{M}$ — `Exact Lacunary`, `NestedMultiCross`)**: Grouping $s = O(\ln\ln N)$ Loewner drops gives scale separation $\ge (\ln N)^2$ in every direction. Every $v \in B_i$ lies in the unique negative cone $\operatorname{cone}(-a_{q^*}, -b_{q^*})$ of a hull vertex $q^* \in \mathrm{CH}(O_{<i})$, forcing a strict CW turn at $q^*$ regardless of $\|v\|$. Telescoping $\sum_i \min(1, |B_i|/S_i) \ge \frac{1}{\ln(1+\rho(N))}\ln(S_{r'}/S_1) = \Omega(\sqrt{\ln N})$ gives $\mathbb{P}(\mathrm{Simple}) \le \exp(-c\sqrt{\ln N})$.
    - **Case II ($r < \sqrt{M}$ — Single Remaining Sub-Gap: Pure 1D Collapse `FlatHorizon+VLac`)**: Some interval $[a_i, a_{i+1}]$ has $M' \ge \sqrt{M}$ `Det4` drops with $\lambda_1(\Sigma_{a_{i+1}}) > \frac{1}{16}\lambda_1(\Sigma_{a_i})$ while $\lambda_2$ drops by $4^{-M'}$. Empirically both $U_{\mathrm{cw}}$ and $G_{\mathrm{zono}}^{(4)}$ still grow logarithmically.

## 3. Next Step (Wave 54C)
Close **Gap 4 Case II** (pure 1D collapse `FlatHorizon+VLac`) and run a **Stage 2 Skeptical Audit** of the complete Wave 54A+54B+54C unconditional proof of $o(n^{-2/3}(1+\ln n)^3)$ before starting Stage 3 Lean 4 formalization.
