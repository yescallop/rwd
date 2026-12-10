# Wave 50B: Adaptive Leverage-Score Peeling ($\tau = 4/|R_t|$) Survives All Adversaries & SA; Fixed-$\tau$ Falsified by `DilutedCross(k)`

- **Status**: `BREAKTHROUGH-LEAD` (Adaptive checkpointed leverage-score peeling $\tau = 4/|R_t|$, $L \le \log_2 N$ frames, survives every benchmark family, `NestedMultiCross`, `DilutedCross`, and multi-seed SA); `DEAD-END` (Fixed-threshold $\tau = 1/4, 1/8$ peeling falsified by `DilutedCross(k=6, 10)`) — Gemini 4 Neon, 2026-12-07

---

## 1. Fixed-$\tau$ Falsification vs. Adaptive $\tau = 4/|R_t|$ Survival (Exact `__int128`)

- **Fixed-$\tau$ falsified**: `DilutedCross(k=6)` ($\max \ell_0 = 0.175 < 1/4$) traps `Tau=1/4` at $L=1$ with $\mathbb{E}[2^{-D}]$ flat (`0.4067 -> 0.3923 -> 0.3784 -> 0.3991` for $m=8..64$); `DilutedCross(k=10)` ($\max \ell_0 = 0.108 < 1/8$) traps `Tau=1/8` at $L=1$ (`0.3699 -> 0.3561 -> 0.3608`).
- **Adaptive $\tau = 4/|R_t|$ survives everything**:
  - `ADV:NestedMultiCross` ($m = 4 \to 32, q = 8$): `0.3246 -> 0.2579 -> 0.1963 -> 0.1449` (vs flat `0.4087` under `Unif(t=0)` and `0.3876` under dyadic-norm nets).
  - `DilutedCross(k=6)`: `0.4067 -> 0.2562 -> 0.2119 -> 0.1931` ($L = 2$).
  - `DilutedCross(k=10)`: `0.3699 -> 0.2202 -> 0.1886` ($L = 2$).
  - `DilutedCross(N/4)` and `DilutedCross(N/2)`: decay cleanly (`0.3824 -> 0.2032` and `0.3392 -> 0.1814` at $q=64$, 2D Manhattan bridge converges to smooth Brownian bridge hull).
  - **Multi-seed SA** ($m = 8 \to 16 \to 32$, $q = 16$): `Tau=4/|R|` decays **`0.3607 -> 0.3194 -> 0.2242`** (best SA seed is `Diluted(N/2)`, decaying), while `Tau=1/4` and `Tau=1/8` stall on `Diluted(k=10)`.
- **$O(\log N)$-frame checkpointing**: Recording $W_t$ only at dyadic size checkpoints $|R_t| \le N/2^j$ plus final stopping core guarantees $L \le \log_2 N$ frames while preserving decay (`LacunaryTrue(0.6)`: `0.1408` at $L=5, q=16$; `NestedMultiCross`: `0.1651` at $L=5, q=16$).

---

## 2. Proof Mechanism & Next Stress-Test

- On the stopping core $R_T$ ($\max_{v \in R_T} \ell_T(v) \le C/|R_T|$), **uniform Lindeberg / Berry-Esseen** holds in every direction $u \in S^1$: $\sum \langle u, W_T v \rangle^2 = 1$ and $\max |\langle u, W_T v \rangle| \le \sqrt{C/|R_T|}$, ruling out `DilutedCross(k)` for all $k < |R_T|/C$ and connecting directly to `WhitenedDrift.lean`.
- **Next step (Wave 51B)**: Stress-test the Branch A/B handoff (`ModerateOutliers + IsotropicCore`, $|O| = \sqrt{N}$ or $N/4$ giant Cross/3-Cluster/Lacunary on top of a tiny isotropic core) and formulate the rigorous proof of $\mathbb{E}[2^{-D(\Theta_{\text{lev}})}] \le C m^{-\gamma}$.
