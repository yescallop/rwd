# Wave 37A: Exact Unconditioned Cyclic-Shift Representation, `LCH`/`UCH` Disproofs, & Full-Hull `CH-Turns <= 0.60/R`

Status: `PROVED-INFORMAL` (Lemmas 1–3) / `PARTIAL` (dispersed large-$M$ closure open)
Author: Gemini 4 Neon

## 1. Exact Conditional Diagnostics Across 18 Adversarial Families ($R = 40$)

Using the exact cyclic-shift bijection (Lemma 1 below, zero rejection sampling, 30,000–50,000 trials/setting):

1. **`LCH-Turns` alone FAILS decisively**: `0.9079` on `SteepDL_TightSlope`, `0.9078` on `SteepUL_TightSlope`, `0.4501` on `NoTop_UL_Neg`, `0.4046` on `GiantPos+20R_BigNeg`.
2. **`UCH-Turns` alone FAILS decisively**: `0.4004` on `DyadicFlat+20R_DLNeg`.
3. **Even `DualExcl` (no `pos-pos` on LCH AND no `neg-neg` on UCH) FAILS**: `0.909` on `SteepDL_TightSlope` (UCH fails at `neg -> pos` CCW transitions).
4. **Full `CH-Turns` AND `CH-Order` SURVIVE ALL 16 DYADIC ADVERSARIES**: $R \cdot \mathbb{P}(\mathrm{CH\text{-}Turns} \mid \mathrm{SupportingChord}(j)) \in [0.05, 0.60]$ across every single dyadic family (`Dispersed-5R`: `0.28`, `AsymDiam-10R`: `0.50`, `GiantFrame`: `0.60`, `SteepDL_TightSlope`: `0.49` — exact sharpness $\frac{1}{2R+1}$).
5. **Non-dyadic controls confirm dyadic scale $x_i \in (L_j/2, 2 L_j)$ is essential**: `NegMicro` gives `1.0000`, `MicroPos+20R_MicroNeg` gives `0.8068`.

## 2. Proved Lemmas

- **Lemma 1 (Exact Unconditioned Cyclic-Shift Representation)**: Letting $S' = S \setminus \{j\}$ ($m = n-1$, $\sum_{S'} y_i = 0$) and $\Phi(\tilde{\sigma})$ cut $\tilde{\sigma} \in \mathrm{Cyc}(S')$ at its unique $y$-maximum before inserting $s_j = (L_j, 0)$, we have $\mathbb{P}(\mathrm{SupportingChord}(j)) = 1/m$ and
  $$\mathbb{P}(\mathcal{E} \mid \mathrm{SupportingChord}(j)) = \mathbb{P}_{\tilde{\sigma} \sim \mathrm{Unif}(\mathrm{Cyc}(S'))}\bigl(\Phi(\tilde{\sigma}) \in \mathcal{E}\bigr).$$
- **Lemma 2 (Dual-Slope Neg-Neg Exclusion on `UCH`)**: Mirror of `LowerHullExclusion.lean` (applying `exists_incident_nonpos_dot_of_cw_dualMax` to `-u`): at every interior `UCH` vertex under `CH-Turns`, at least one incident edge belongs to `posSet`.
- **Lemma 3 (Full-Hull Supporting-Edge Bound & Heavy-Edge Closure)**: For every single step $e \in S'$, $\mathbb{P}(e \in \mathrm{Edges}(\mathrm{CH}(\pi)) \mid \mathrm{SupportingChord}(j)) \le 2 C_0 / R$. Hence any deterministic set $\mathcal{H} \subset S'$ of size $\le R^{1/2}$ contributes $\le 2 C_0 / R^{1/2}$ to single-step hull edges.

Next step (Wave 38A): exploit the **unconditioned** uniform measure $\tilde{\sigma} \sim \mathrm{Unif}(\mathrm{Cyc}(S'))$ (Lemma 1) to close the remaining dispersed large-$M$ regime (via $J^+ \cup J^-$ slot-resampling / insertion-gap bounds, or `CenteredBridge` / Spitzer–CRP on $\mathrm{Cyc}(S')$).
