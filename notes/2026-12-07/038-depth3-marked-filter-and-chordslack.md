# Wave 34B: Minimum-Marking Filter Confirmation (`1.33`–`1.80`), Convex-No-Orphan Proof, Reflex-Orphan Disproof ($n \ge 8$), & Fixed-Frame `ChordSlack`

Status: `PARTIAL`
Author: Gemini 4 Neon

## 1. Minimum-Marking Filter Confirmed on Both $n=8, 9$ All-Ray Witnesses

Restricting to **Marked Union** (rays belonging to at least one tight 3-ray closed half-plane, i.e., depth-reducing rays) or **Marked Middles** completely excludes the bad near-collinear rays on both Wave 33B witnesses:
- **$n=8$ witness**: All-ray `Ratio_Fib = 0.9529` $\to$ **Marked Union `1.3320`** (`Ratio_Delta = 1.3728`, `Top/Orph = 1.0393`), **Marked Middles `1.8001`** (excludes the $1.89^\circ$ pair $\{3, 4\}$).
- **$n=9$ witness**: All-ray `Ratio_Fib = 0.9621` $\to$ **Marked Union `1.3288`** (`Ratio_Delta = 1.3604`, `Top/Orph = 0.8393`), **Marked Middles `1.5824`** (`Top/Orph = 1.0264`, excludes $\{3, 4, 5\}$).

## 2. Convex-No-Orphan Theorem (Proved) & Pointwise Reflex-Orphan Disproof ($n \ge 8$)

- **Proved (`Convex(π) => Orph(π) = 0`)**: Deleting $v_r$ and scaling $v_{r-1} \mapsto (1+\alpha_L)v_{r-1}$, $v_{r+1} \mapsto (1+\alpha_R)v_{r+1}$ preserves strict CCW angular order and zero sum, so $\pi \setminus r$ remains a strictly convex simple $(n-1)$-gon for every $r$.
- **Disproved (`Orph(π) <= ∑ 2m^-(π, -v_r)` for $n \ge 8$)**: Holds at $n=7$ (`0 / 16,371` SA instances, min `1.000`), but fails at $n=8$ (exact-rational witness `2/3`: 1 reflex vertex covering 1 ray, 3 orphan rays) and $n=9$ (`2/4`: 1 reflex vertex covering 1 ray, 4 orphan rays). Marked $w_{\text{prod}}$ per-polygon ratio hits `0.0000`. Meanwhile `∑ 2m^- = 0 => Orph = 0` had **0 exceptions** across 20,000+ SA instances.

## 3. Fixed-Frame Chord Obstruction (`ChordSlack`)

No purely combinatorial lower bound on `FinSlack` exists (`FinSlack ≡ 0` as $|v_r| \to 0$). Instead, `86.5%–92.0%` of non-cone failures are direct crossings of the inserted edge $v_r$ itself. Evaluating static chord crossings of $[p_k - v_r, p_k]$, $[p_k, p_k + v_r]$, and $[p_k - \alpha_L v_L, p_k + \alpha_R v_R]$ against the unmodified sub-chains of $\sigma$ (`ChordSlack`, 0 false positives) captures **57.5%–58.9%** of `FinSlack` and lifts Marked-Union `(Top + Chord)/Orph` on the $n=9$ witness from `0.8393` to **`1.0702 > 1`**.
