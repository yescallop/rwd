# Wave 45A: Audit of Polynomial MGF Mechanisms for Pair-Swap CCW Protrusions ($\mathbb{E}[2^{-U(\mathcal{P})}] \le C m^{-\gamma}$)

- **Status**: `PARTIAL` (Stage 1 random matching proved mandatory via `FIXED_Twin_St2`; half-plane interleaving, 1-pair deletion, and $r=4$ bowtie union bound refuted; two viable architectures isolated: Isotropic Whitening + Dyadic Time-Shell Excursion Dichotomy and Sub-Poissonian MGF) — Gemini 4 Neon, 2026-12-07

---

## 1. Sharp Obstructions Proved

1. **Stage 1 Random Matching Is Mandatory**: Fixing an arbitrary matching $M$ (`FIXED_Twin_St2`, $a_k = \frac{1}{2}w_k + \varepsilon_k w_k^\perp$, $b_k = \frac{1}{2}w_k - \varepsilon_k w_k^\perp$) yields $\mathbb{P}_\tau(U = 0) = 0.355$, $\mathbb{E}_\tau[2^{-U}] = 0.588$ at $m = 30$, whereas uniform Stage 1 + Stage 2 on the same $S'$ drops to $\mathbb{P}(U = 0) = 0.025$, $\mathbb{E}[2^{-U}] = 0.150$.
2. **Half-Plane Interleaving Fails**: Conditioning on $S_-$ and alternating `+ - + - ...` collapses $|\mathrm{CH}| \le 4$ for all $\pi \in S(S_+)$.
3. **1-Pair Deletion Is Non-Monotone**: $\mathbb{P}(U_m < U_{m-1}) = 0.220$ vs. $\mathbb{P}(U_m > U_{m-1}) = 0.270$ on `Gaussian` ($m = 20$).
4. **Cycle-Lemma $r$-gon Union Bound Breaks at $r = 4$**: Exact 5-line proof works for $r = 3$ ($\mathbb{P}(|\mathrm{CH}(V_{\text{even}})| = 3) = O((\ln m)^2/m)$), but bowtie visit orders ($1 \to 2 \to 4 \to 3 \to 1$) allow all $k_2$ shifts of diagonal $A_{2 \to 4}$ inside $[0,1]^2$. Literature (Baxter 1961; Kabluchko–Vysotsky–Zaporozhets 2016) gives distribution-free formulas only for expectations ($2 H_{m-1}$), not lower tails ($\mathrm{Var}(|\mathrm{CH}|)$ varies from `1.80` to `3.09` at $m = 30$).

---

## 2. Two Viable Architectures

1. **Architecture 1 (Isotropic Whitening + Dyadic Time-Shell Excursion Dichotomy)**:
   - Whiten via $\mathrm{GL}_2^+(\mathbb{R})$ to $\sum s = 0, \sum s s^\top = I_2$, $\Delta = \max \|s\|$.
   - **Light Regime ($\Delta \le m^{-\delta}$)**: $K = \Omega(\delta \ln m)$ geometrically separated time-shells $I_j = [M^j, M^{j+1}]$ around $v_{\max,y}$ (and $v_{\max,x}$) yield $\mathbb{E}[2^{-U}] \le (1 - p_0/2)^K \le C m^{-\gamma}$ (even single-direction dyadic shells at $m = 128$ give $\mathbb{E}[2^{-\text{shells}_y}] \in [0.20, 0.30]$ across all 6 adversaries).
   - **Heavy Regime ($\Delta > m^{-\delta}$)**: $H \le 2 m^{2\delta} \le 2 m^{1/4}$ heavy steps split the walk into $H$ light blocks of length $\Omega(m^{1-2\delta})$, recursing via corner normal cones or the Light Regime.
2. **Architecture 2 (First Moment + Sub-Poissonian MGF)**:
   - Empirically $\mathbb{E}[2^{-U}] < e^{-\mathbb{E}[U]/2} \approx C m^{-0.52}$ across all 7 adversaries (`Gaussian` through `Reg2mGon` and `Lacunary_Tri`). Splits into proving $\mathbb{E}[U(P)] \ge c \ln m$ (Cycle Lemma on $V_{\text{all}}$) and negative cylinder dependence.
