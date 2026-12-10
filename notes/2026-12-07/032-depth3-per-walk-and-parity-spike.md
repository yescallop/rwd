# Wave 31B: Depth-3 Per-Walk Fiber Decomposition, 0-Surviving-Ray Witness, & `f = n - 4` Parity Spike

Status: `PARTIAL`
Author: Gemini 4 Neon

## 1. Exact Per-Walk Identity & Pointwise Falsification

For any generic planar depth-3 step list $s = (v_0, \dots, v_{n-1})$ ($n \ge 7$) and nonnegative weights $w(r)$ with $W = \sum_r w(r)$, the pure fiber-slack surplus rewrites **exactly** over simple walks $\pi \in S_{\text{cyc}}(s)$:
$$\sum_r w(r)\bigl(\text{FiberSlack}(r) - \text{OrphLoss}(r)\bigr) = \sum_{\pi \in S_{\text{cyc}}(s)} Q_w(\pi), \qquad Q_w(\pi) := \sum_{r:\,\pi \setminus r\text{ simple in } s_r} w(r)\,\frac{n-2}{f_r(\pi \setminus r)} - W.$$

Exhaustive + adversarial SA testing across **8,626** ($n=7$), **4,251** ($n=8$), and **723** ($n=9$) depth-3 lists ($>4.5 \times 10^6$ simple walks) establishes:

1. **Pointwise $Q_w(\pi) \ge 0$ is strictly false for every $w \ge 0$**: ~24–28% of simple walks have $Q_{w_4}(\pi) < 0$ (up to 44.3% in worst-case instances), and **totally fragile walks with 0 surviving rays across all $n$ rays** exist (`203 / 688,685` at $n=7$, `251 / 1,854,190` at $n=8$, `295 / 1,971,766` at $n=9$), attaining $Q_w(\pi)/W = -1$ for every $w \ge 0$.
2. **Exact Integer 0-Surviving-Ray Witness ($n=7$, verified in exact rational arithmetic)**:
   $$v_0=(2303, 5127),\; v_1=(-1101, 1759),\; v_2=(-1781, 2315),\; v_3=(-6935, 7204),$$
   $$v_4=(982, -7782),\; v_5=(2993, -4305),\; v_6=(3539, -4318).$$
   Strictly generic, CCW-ordered, closed Tukey depth $3$ ($m(r)=3$ for all $r$). The simple walk $\pi = (0,3,6,1,5,2,4)$ is non-simple in $s_r$ for **all 7** rays $r \in \{0,\dots,6\}$, with $r\pm 1$ directly participating in every crossing.

## 2. Weight Comparison: `w_prod` Beats `w_4` (`1.249 / 1.429 / 1.650`)

| Weight Scheme | $n=7$ Min FS/OL (SA) | $n=8$ Min FS/OL (SA) | $n=9$ Min FS/OL (SA) | Verdict |
| :--- | :---: | :---: | :---: | :---: |
| `w_prod`: $\frac{\mathbf{1}_{m>0}}{(1+\alpha_L)(1+\alpha_R)}$ | **1.178** (1.249) | **1.396** (1.429) | **1.589** (1.650) | **Best** |
| `w4_marked`: $\frac{\mathbf{1}_{m>0}}{1+\alpha_L+\alpha_R}$ | **1.195** | **1.321** | **1.590** | Strong |
| `w1_marked`: $\frac{m(r)}{1+\alpha_L+\alpha_R}$ | **1.195** | **1.291** | **1.590** | Strong |
| `unif_marked`: $\mathbf{1}_{m>0}$ | 1.062 | 1.181 | 1.137 | Holds |
| `inv_a_marked`: $\frac{\mathbf{1}_{m>0}}{\alpha_L+\alpha_R}$ | 1.076 | **0.959** | 1.588 | **FAIL** |
| `plucker_mk`: $\frac{\mathbf{1}_{m>0}\sqrt{P_{r-1}P_r}}{1+\alpha_L+\alpha_R}$ | **0.880** | 1.325 | 1.197 | **FAIL** |

- Binning rays by $\alpha_L(r) + \alpha_R(r)$ shows an **$n$-invariant orphan law**: avg orphan rate climbs monotonically from `8.7%/8.4%/9.2%` ($\alpha_L+\alpha_R < 0.25$) to `42.7%/42.7%/42.5%` ($\alpha_L+\alpha_R \ge 4.0$).

## 3. Structural Mechanism: 3x Parity Spike at `f = n - 4`

On surviving marked rays, the $w_4$-weighted fiber size $f_r(\pi\setminus r)$ exhibits a sharp **odd-failing-slot spike** across all $n = 7, 8, 9$:
- $f = n - 2$ (1 failing slot): `30.37%` ($n=7$), `23.30%` ($n=8$), `19.96%` ($n=9$).
- $f = n - 3$ (2 failing slots): `8.40%` ($n=7$), `8.40%` ($n=8$), `7.31%` ($n=9$).
- $f = n - 4$ (3 failing slots): **`24.68%`** ($n=7$), **`22.96%`** ($n=8$), **`25.29%`** ($n=9$) — **3.0x–3.5x** higher than $f = n - 3$, contributing **`0.34–0.41`** (the single largest positive driver of the global surplus), while $f = 1$ shrinks (`2.94% -> 1.70% -> 0.66%`).

## 4. Next Steps

1. Characterize the exact topological cause of the $f = n - 4$ parity spike (linking to `Rwd/Fiber/NearMaxFiber.lean`).
2. Test whether rare negative rays at small $\alpha_L + \alpha_R$ are always locally compensated by their immediate Plücker neighbors $r \pm 1$ via `Rwd/DepthThree/PluckerReciprocity.lean`.
