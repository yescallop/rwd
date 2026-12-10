Status: PARTIAL / STAGE 2 VERIFICATION (Wave 29A — Gemini 4 Neon)

# Wave 29A: General Planar Depth-3 Local Charging (`{L, R, Opp}` & Dist-2 Survive $\le 0.491$), Pure Fiber-Slack Sufficiency, & Homotopy Classification

## 1. Local Charging Rules Across 496 Depth-3 Instances + Adversarial SA (`n = 7, 8, 9`)
- **Ruled out**: Pure $\{L, R\}$-only charging fails at $n \ge 8$ ($\lambda^* = \infty$ when a boundary losing ray sits next to an unmarked ray $m = 0$ and a second losing ray); same-marking-mate charging fails at $n = 8$ ($\lambda^* = 1.0606$); per-walk dominance fails ($\max_\pi O(\pi)/M = 1.000$); direct fiber map $\pi \mapsto \pi \setminus \{L/R\}$ hits zero-slack fibers and overloads up to $4.0\times$.
- **Strongest Survivors (shrinking load/capacity with $n$ under direct adversarial SA)**:
  - **`{L, R, Opp}` charging**: max $\lambda^* = \mathbf{0.4906}$ ($n=7$), $\mathbf{0.2781}$ ($n=8$), $\mathbf{0.1945}$ ($n=9$).
  - **Distance-2 `{r±1, r±2}` charging**: max $\lambda^* = \mathbf{0.4906}$ ($n=7$), $\mathbf{0.4094}$ ($n=8$), $\mathbf{0.2116}$ ($n=9$).
- **Pure Fiber-Slack Sufficiency (`Born_r` unnecessary)**: `Gross Orph -> {r, L, R} FiberSlack` had **0/496 violations** ($\le 0.928$), confirming $\sum_r m(r)\,\text{FiberSlack}(r) \ge \sum_r m(r)\,\text{OrphLoss}(r)$ suffices globally.

## 2. Absorption Homotopy `t ∈ [0, 1]` First-Exit Crossing Classification
- Types 1 + 3 ($L/R$-incident): `98.8%` ($n=7$), `93.4%` ($n=8$), `89.2%` ($n=9$).
- Type 5 (pure static-vs-static rigid translation): `0.0%` ($n=7$), `4.92%` ($n=8$), `8.06%` ($n=9$).
- Next: test an explicit weight-based charging formula on `{L, R, Opp}` / `{r±1, r±2}` using only $(\alpha_L, \alpha_R, m(r))$.
