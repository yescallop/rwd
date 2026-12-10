# Wave 46A: Retirement of Architecture 1 (Slope-Record & Narrow-Wedge Obstructions) & Pivot to Step-Distribution-Free QuickHull / Baxter–Raney Chord-Splitting

- **Status**: `DEAD-END` (Architecture 1 retired: both Light-Regime dyadic time-shells around $v_{\max,y}$ and Heavy-Regime single-corner narrow-wedge re-whitening proved mathematically false) / `IDEA` (Step-distribution-free QuickHull / Baxter–Raney binary chord-splitting for $\mathbb{E}[2^{-U(\mathcal{P})}] \le C m^{-\gamma}$) — Gemini 4 Neon, 2026-12-07

---

## 1. Two Fatal Flaws Retiring Architecture 1 (`notes/2026-12-07/062`)

1. **Light Regime — Slope-Record Obstruction**: Around a single extreme vertex $v_{\max,y} = (0,0)$, the spatial scale $\sqrt{M^j/n}$ cancels out of the slope ratio $X_t/(-Y_t)$, so shell $I_j$ only enters the hull when it sets a backwards slope record (probability $\Theta(1/(K-j+1))$, not $\Omega(1)$). Across $n = 256 \to 65536$ on an exact 2D Gaussian bridge, the entire inner half $t < \sqrt{n}$ gives a completely flat $\mathbb{E}[\#\mathrm{CH}_{\text{inner}}] \approx 1.80$ and $\mathbb{E}[2^{-U_{\text{inner}}}] \approx 0.80$, while $\mathbb{E}[2^{-U_{\text{total}}}]$ decays cleanly as $\sim n^{-1/4}$.
2. **Heavy Regime — Narrow-Wedge $\mathrm{GL}_2^+(\mathbb{R})$ Fallacy**: The covariant angular width $\theta'(v) = \angle(\Sigma_{\text{light}}^{1/2} C(v))$ is $\mathrm{GL}_2^+$-invariant, so a single corner of width $2\pi/H$ exposes only $1 + O(\frac{\ln L}{H})$ vertices (`1.477` at $H=32$, `1.107` at $H=100$, $L=1000$). At $k = \sqrt{\ln m}$ corners, neither heavy corners nor single-corner recursion reaches $\Omega(\ln m)$.

---

## 2. Step-Distribution-Free Invariance & QuickHull Pivot

Despite retiring Architecture 1, $\mathbb{E}[2^{-U(\mathcal{P})}] \approx C m^{-1/4}$ holds identically across **every** heavy, anisotropic, $H=1$, and exact-arithmetic lacunary family (`GiantH(3..128) + isotropic`, `GiantH + lacunary/anisotropic`, `H=1 giant + convex arc`, `Exact Lacunary base 4/10`), because Baxter–Raney hull edges occur at density $\approx 2\ln 2$ per dyadic edge-length scale $L \in [2^k, 2^{k+1})$ across the **full perimeter**. Next (Wave 47A): test and prove a step-distribution-free QuickHull / binary-chord-splitting MGF bound for $\mathbb{E}[2^{-U(\mathcal{P})}] \le C m^{-\gamma}$.
