# Note 076 — Track 3 Wave 53B: Adversarial Reset Falsified, Finite-$N$ 1D Excursion Tail Proved, and $2^{-U_{\mathrm{cw}}}$ Exponent Ceiling Audit

**Date (UTC+8)**: 2026-12-07
**Track**: Track 3 — Breaking Unconditional $O(n^{-2/3}(1+\ln n)^3)$

## Summary
Wave 53B ruthlessly audited the cross-scale reset bound, proved the finite-$N$ 1D excursion tail, and computed the true unconditional exponent of the `HalfMax + Det4` + Low-Leverage Core pipeline:

1. **Adversarial-$\mathcal{F}_{jL}$ $O(1)$-Reset for $S_{\mathrm{prox}}((j+1)L; u)$ is FALSIFIED**:
   - If $K$ coarse blocks are piled at $d(b, L) = 0$, their $L$-level refinements have Rayleigh maxima $M_{(1)} \approx \sigma_k\sqrt{2\ln K}$ with gap spacing $\sim \sigma_k / \sqrt{2\ln K}$, so at scale $\sigma_{j+1} = 2^{-L/2}\sigma_k$, $\mathbb{E}[S_{\mathrm{prox}}^{\mathrm{oth}}((j+1)L; u)] = \Theta(2^{-L/2}\sqrt{\ln K}) \to \infty$ as $K \to \infty$ (C++ verified at $L = 3, 6, 8$, $K = 4 \to 1024$: `0.886 -> 1.425 -> 1.804 -> 2.127 -> 2.545` at $L=3$).
   - Unconditional multi-scale excursion counting in 1D does concentrate ($\mathbb{E}[\text{frac\_bad}] = 0.0166$ at $B=5$), via Vervaat + exponential ergodicity of the 3D Bessel bridge.

2. **Exact Finite-$N$ 1D Excursion Exponential Tail PROVED**:
   - For exchangeable low-leverage 1D steps ($\sum x_i = 0$, $\sum x_i^2 = 1$, $\max |x_i| \le C_0/\sqrt{n}$), $\mathbb{P}(S_{\mathrm{prox}} > M) \le C e^{-c M}$ holds unconditionally for all finite $n$ via:
     1. Tie-free Cycle Lemma reduction $\mathbb{P}(S_{\mathrm{prox}} > M) = n \cdot \mathbb{P}(S_{\mathrm{prox}} > M \text{ and } E_0)$ + level-set slicing.
     2. Stopping-time geometric decay $(63/64)^J$ via Hoeffding (without replacement) + 4th-moment Hölder/Cauchy-Schwarz.
     3. Finite-$N$ ballot factor $C' C_0 h / n$ via Optional Stopping + 1D Berry-Esseen dyadic induction on $[0, n'/3]$ and reversed $[n'/3, n']$.

3. **CRITICAL EXPONENT CEILING — `2^{-U_cw}` Cannot Break $O(n^{-2/3})$**:
   - Empirical exponents (`wave53b_exponent_audit.cpp`, $m = 32 \to 512$):
     - $\mathbb{E}[(11/12)^{G_{\mathrm{zono}}^{(4)}}]$ decays only as **$m^{-0.058 \text{ to } -0.073}$** (and after stride-$L$ $\Phi_{\mathrm{sup}}$, $\gamma_{\mathrm{core}} \approx 0.005\text{--}0.02$).
     - Increasing block size $B = 2b \ge 4$ makes $\rho_B = 1 - \frac{k}{s(B-s)\binom{B}{s}}$ exponentially worse ($B=2 \Rightarrow 1/2$, $B=4 \Rightarrow 11/12$, $B=6 \Rightarrow 179/180$).
     - **Hard ceiling even at optimal $B = 2$ with ZERO Gap 1/2 loss**: $\mathbb{E}[H(K_m)] \sim 2\ln m$, and a single fixed 2-step pairing captures only $\sim 1/3$ of hull vertices ($\mathbb{E}[U_{\mathrm{cw}}] \approx \frac{2}{3}\ln m$), so $\mathbb{E}[2^{-U_{\mathrm{cw}}}] \approx m^{-0.33 \text{ to } -0.42} \gg m^{-2/3}$.
   - **Structural takeaway**: Breaking $n^{-2/3}$ unconditionally requires contraction $z < 2/3$ per hull vertex (e.g., killing $W_{\mathrm{cw}}$ peaks too so $\mathbb{E}[2^{-H_m}] \approx m^{-1.00}$) or multi-scale/interior crossing contraction beyond the outer hull.
