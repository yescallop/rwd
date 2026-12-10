# Wave 49A: Audit of Three `U_cw(P)` Proof Mechanisms — Negative Correlation & Single-Frame `K`-Directions Falsified; Dyadic Re-Whitened Net & Adjacent-Edge Spitzer-Raney Isolated

- **Status**: `DEAD-END` (Mech A negative correlation / Janson / block super-additivity; Mech B single-frame uniform or step-normal `K` directions); `PARTIAL` (Dyadic-norm re-whitened `O(log N)`-scale direction net & adjacent-edge constrained 2D Spitzer-Raney injection $\Psi$) — Gemini 4 Neon, 2026-12-07

---

## 1. Exact `__int128` Benchmark Data ($m = 4, 8, 16, 32$)

| Family | $m=4$ $\mathbb{E}[2^{-U_{\mathrm{cw}}}]$ | $m=8$ | $m=16$ | $m=32$ | $m=32$ $P(U_{\mathrm{cw}}=0)$ | $m=32$ $\mathbb{E}[2^{-D_{32}}]$ (Unif-32) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| **Regular $2m$-gon** | `0.30481` | `0.23481` | `0.17393` | `0.12683` | `0.02272` | `0.18594` ($\mathbb{E}[M_{32}]=9.23$) |
| **Lacunary3** | `0.23247` | `0.17112` | `0.12592` | `0.09653` | `0.00916` | `0.15262` ($\mathbb{E}[M_{32}]=9.11$) |
| **LacunaryStrict** | `0.23700` | `0.17395` | `0.12581` | `0.09621` | `0.00968` | `0.15420` ($\mathbb{E}[M_{32}]=9.02$) |
| **3-Cluster** | `0.24918` | `0.21451` | `0.16566` | `0.12321` | `0.02304` | `0.22571` ($\mathbb{E}[M_{32}]=7.72$) |
| **Cross** (2-Axis Isotropic) | `0.25836` | `0.20865` | `0.16214` | `0.12318` | `0.02013` | **`0.46647`** ($\mathbb{E}[M_{32}]=4.05$) |

---

## 2. Falsifications

- **Mechanism A (Negative Correlation / Block Super-Additivity / Hazard Rate)**: Falsified on Regular $2m$-gon ($m=32$): adjacent $p_2/p_1^2 = 2.339$, non-adjacent $1.036$, and **super-Poissonian** variance $\mathrm{Var}(U_{\mathrm{cw}}) = 6.325 > \mathbb{E}[U_{\mathrm{cw}}] = 4.556$ (killing Janson/Suen/NA). Block merging is sub-additive, and bounding $\sum_{r=0}^{m-1} h(r) \ge \gamma \ln m$ is equivalent to $P(U_{\mathrm{cw}}=0) \le m^{-\gamma}$.
- **Mechanism B (Single-Frame $K$-Direction Extremal Decoupling)**: Surprisingly works on `Lacunary3` (`0.1526`) and `LacunaryStrict` (`0.1542`), but **falsified by `Cross` (2-Axis Isotropic)** (`Unif-32` and `Unif-128` both stall at $\mathbb{E}[M_K] \approx 4.05$ and $\mathbb{E}[2^{-D_K}] \approx 0.466$ despite $\mathrm{Cov}(S') \approx c I_2$). Step-normal adaptive directions (`Adpt-32`) fail on tight `3-Cluster` / nested `Cross + 3-Cluster`.

---

## 3. Two Surviving Wave 49B Paths

1. **Dyadic-Norm Re-Whitened $O(\log N)$-Scale Direction Net**: For each $j = 0, \dots, \lfloor \log_2 N \rfloor$, whiten the smallest $N / 2^j$ steps of $S'$ and place $O(1)$ uniform directions in each frame (deterministic from $S'$ alone, bypassing `Cross` and nested `Cross + 3-Cluster`).
2. **Adjacent-Edge Constrained 2D Spitzer-Raney Injection $\Psi$**: Splitting a cyclic walk $w \in \mathcal{W}_k$ at its $k$ CCW hull vertices into $k$ cycles gives a distribution-free injection $\Psi : \mathcal{W}_k \hookrightarrow \{\sigma \in S_N : \mathrm{cyc}(\sigma) = k\}$, giving naive bound $\begin{bmatrix} N \\ k \end{bmatrix} / (N-1)! \sim \frac{(\ln N)^{k-1}}{(k-1)!}$ (losing a factor of $N$, or $\sqrt{N}$ in $\sum 2^{-k}$, only because it ignores the adjacent-edge corner-cone constraint). Incorporating the corner-cone constraint explains the exact tightness $P(|\mathrm{CH}| = 3) \le \frac{2}{(N-1)(N-2)}$ and is the exact missing factor for $\mathbb{E}[2^{-|\mathrm{CH}|}] \le C N^{-\gamma}$.
