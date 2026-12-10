# Wave 36B: Depth-3 Exact SA ($n=7..10$), First-Collision Pinch Attribution, & Reflex-Coverage Conservation

Status: `PROVED-INFORMAL` (Reflex-Coverage Conservation Lemma) / `PARTIAL` (Marked-Union SA verified $n=7..10$)
Author: Gemini 4 Neon

## 1. Deep Exact-Integer SA ($n = 7, 8, 9, 10$): `w_unif` vs. `w_prod` on Marked Union

Exact-integer C++ (`__int128`) SA across random, minimal-`MU` (`|MU| = 3`), 3-huge-ray, 2-antiparallel-huge-ray, and 3-cluster tripod seeds verified **0 counterexamples** for both `w_unif = 1` and `w_prod(r) = 1 / ((1 + α_L(r))(1 + α_R(r)))`:

| $n$ | Min `unif_TC` | Min `unif_FS` | Min `w_prod_TC` | Min `w_prod_FS` | Min `minimax_TC` | `w_prod_TC` on worst `unif_TC` |
| --- | --- | --- | --- | --- | --- | --- |
| 7 | **1.0936** | **1.1330** | **1.1168** | **1.2064** | **1.2308** | 1.9399 |
| 8 | **1.0820** | **1.2903** | **1.0600** | **1.2489** | **1.2308** | 1.1500 |
| 9 | **1.0930** | **1.2522** | **1.2138** | **1.3413** | **1.4331** | 1.6627 |
| 10 | **1.3069** | **1.4413** | **1.3106** | **1.5643** | **1.6441** | 2.4423 |

- Unbounded weights fail immediately (`α_L α_R`: `0.919, 0.835, 0.715`; `1/(α_L α_R)`: `0.992, 0.995`).
- Single rays fail badly (`TC/Orph` down to `0.61`); `TopSlack` alone is insufficient (`Top/Orph = 0.836` on every ray of the worst $n=7$ config).

## 2. First-Collision Pinch Attribution & Local 2-Opt Uncrossing

- **Case 2 (interior reflex vertex-edge pinch)** accounts for **95.1%–97.0%** of all orphans; Case 1 is **3.0%–4.9%**; Cases 3 & 4 are **0.00%**.
- **$v_L / v_R$ expansion** drives **89.4%–96.0%** of all orphans (**54.8%–75.9%** tip-only stabbing by an expanding endpoint of $v_L$ or $v_R$, **16.7%–33.0%** tip+edge, **6.4%–10.8%** edge-only).
- A single 2-opt subchain reversal resolves **93.0%–96.9%** of all orphans into a surviving $(n-1)$-gon $\sigma \in \mathrm{Surv}_r$, though per-ray capacity-constrained matching saturates at **70%–73%** due to single high-$\alpha$ rays.

## 3. Exact Reflex-Coverage Conservation Lemma (Proved, 34,858/34,858 Verified)

For every ray $r$ and every non-orphan $\pi \in S_{\text{cyc}}(s) \setminus \mathrm{Orph}_r$ with projection $\sigma = \pi \setminus r \in \mathrm{Surv}_r$:
$$m^-(\pi, -v_r) = m^-(\sigma, -v_r).$$
*Proof:* All surviving edges retain identical directions under $s \to s_r$ ($1+\alpha_L, 1+\alpha_R > 0$), so vertices not incident to $v_r$ preserve $m^-$. Neither endpoint of $v_r$ covers $-v_r$ in its open cone ($v_r \times (-v_r) = 0$). The merged vertex $p_k$ of $\sigma$ cannot cover $-v_r$, since inserting $v_r$ at a cone-failing vertex shifts the turning number from $\pm 1$ to $0$ or $\pm 2$, contradicting simplicity of $\pi$. $\square$

Next step (Wave 37B): test the 3-way Plücker-weighted neighbor charging split $\mathrm{Orph}_r = \mathrm{Orph}_r^{\text{self}} \sqcup \mathrm{Orph}_r^L \sqcup \mathrm{Orph}_r^R$ and the cross-ray survival/reflex coupling between $\mathrm{Orph}_r^L$ and ray $r - 1$ ($\alpha_R(r-1)\alpha_L(r) < 1$).
