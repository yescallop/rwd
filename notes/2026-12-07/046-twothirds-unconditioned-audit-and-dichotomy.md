# Wave 38A: Audit of Unconditioned `Cyc(S')` Mechanisms (A1–A3 Refuted, Half-Plane Depth Lemma, & Giant-Edge/Diffusive Dichotomy)

Status: `PROVED-INFORMAL` (Universal Half-Plane Depth Lemma) / `DEAD-END` (Mechanisms A1–A3, naive 2D Spitzer-CRP, fixed-direction sets)
Author: Gemini 4 Neon

## 1. Refuted Mechanisms (Sharp Worst-Case Obstructions)

- **Mechanism A1 (Resampling $J^+ \cup J^-$ in fixed slots)**: `max P(SimpleWalk) = 1.000` on `SteepDL_TightSlope` and `NoTop_UL_Neg` (`0.960` on `GiantDiamond`) when $y_i$ on $J^\pm$ is tiny.
- **Mechanism A2 (Single-step insertion gap bound for $u \in J^+ \cup J^-$)**: `24/24 (1.000)` simple gaps on `M=1_Dyck` and $\Omega(m)$ simple gaps on `SteepDL_TightSlope`.
- **Mechanism A3 (Resampling all positions of $J^+ \cup J^-$ into fixed $\sigma_{\text{rest}}$)**: refuted by `SubdividedGiantTriangle` (`CH-Order = 0.920`, `SimpleWalk = 0.810`, even with $|\mathrm{CH}(\sigma_{\text{rest}})| = 3$). Any valid proof **must** use the randomness of $\sigma_{\text{rest}}$.
- **Naive 2D Spitzer-CRP injection**: factor $m$ does not cancel ($m \cdot \mathbb{P}_{\pi'}(y \le 0) \approx 7.1\text{--}7.8$ at $R=10$).
- **Pure 1D projections / unnormalized fixed direction sets**: $x$-only fails on `M=1_Dyck`, $y$-only fails on `SteepDL_TightSlope`, fixed directions fail under vertical rescaling $(x,y) \mapsto (x, cy)$.

## 2. Proved Structural Facts & Sharp Dichotomy

1. **Universal Half-Plane Depth Lemma (Proved)**: For every unit vector $\mathbf{n} = (\cos\theta, \sin\theta)$ with $\cos\theta > 0$, choosing $J(\mathbf{n}) = J^+$ ($\sin\theta \ge 0$) or $J^-$ ($\sin\theta < 0$) gives $|J(\mathbf{n})| \ge R$ steps with $\langle \mathbf{n}, s_i \rangle > \frac{1}{2}\langle \mathbf{n}, s_j \rangle > 0$ (symmetrically for $\cos\theta < 0$). Both $J^-$ and the dyadic scale $x_i > L_j/2$ are strictly necessary.
2. **Per-Quadrant `CH-Order` Scaling**: $\min(\mathbb{P}(\mathrm{TR}), \mathbb{P}(\mathrm{BR}), \mathbb{P}(\mathrm{BL}), \mathbb{P}(\mathrm{TL})) \le O(R^{-1/4})$ across all 6 hardest adversaries (`Dispersed-5R` `BR`/`BL` decays cleanly as $R^{-1/4}$: `0.387 -> 0.264 -> 0.178` for $R = 10, 40, 160$).
3. **Sharp Giant-Edge vs. Diffusive Dichotomy**: Every adversary where `SimpleWalk` stays $\Theta(1/R)$ (`M=1_Dyck`, `GiantDiamond`, `SteepDL_TightSlope`, `NoTop_UL_Neg`) is **already killed** by Exact Small-$M$ Closure or the Full-Hull Supporting-Edge Bound ($\le 2 C_0 / R$). Splitting the giant step of `SteepDL_TightSlope` into $K$ equal pieces (`SplitSteepDL`, $R=12$) collapses `SimpleWalk` from `0.0420` ($K=1$) $\to$ `0.0050` ($K=2$) $\to$ **`0.0000`** ($K \ge 4$, 1,000 trials each).
