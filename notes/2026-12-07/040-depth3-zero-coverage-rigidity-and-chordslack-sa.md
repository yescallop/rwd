# Wave 35B: Zero-Reflex-Coverage Rigidity Theorem (`∑ 2m^- = 0 => Orph = 0`) & `Marked-Union (Top + Chord) / Orph > 1` SA Verification

Status: `PROVED-INFORMAL`
Author: Gemini 4 Neon

## 1. Zero-Reflex-Coverage Rigidity Theorem (All $n \ge 3$, All Generic Balanced Planar Step Lists)

> **Theorem.** Let $s = (v_0, \dots, v_{n-1})$ be any generic balanced planar step list, and let $\pi$ be a simple polygon with step list $s$ such that $\sum_{j=0}^{n-1} m^-(\pi, -v_j) = 0$ (no antipodal step $-v_j$ lies in the open turning cone of any reflex vertex of $\pi$). Then for every $r$ with $v_r = \alpha_L v_L + \alpha_R v_R$ ($\alpha_L, \alpha_R > 0$), the reduced polygon $\pi \setminus r$ is simple ($\mathrm{Orph}(\pi) = 0$).

- **Proof summary**: Along the continuous edge-direction-preserving homotopy $\pi(t)$ ($t \in [0, 1]$) shrinking $v_r(t) = (1-t)v_r$ and scaling $v_L(t) = (1+t\alpha_L)v_L$, $v_R(t) = (1+t\alpha_R)v_R$, any first collision at $t^* \in (0, 1]$ falls into four exhaustive pinch cases (exterior pocket extreme vertex, interior vertex-edge, collapsed $v_r(1)=0$ pinch, or interior vertex-vertex 4-ray angular trichotomy), each deterministically forcing $m^-(\pi, -e_j) \ge 1$ for some step $e_j$ of $\pi$.
- **Verification**: For $n=7$ depth-3, strict ray/antipodal alternation makes non-convex zero-coverage polygons impossible (`0 / 488,356`); for $n = 8, 9$, non-convex zero-coverage polygons exist abundantly (up to $n-3$ reflex vertices) with **0 / 297,304** counterexamples (targeted SA down to clearance $3.8 \times 10^{-6}$).

## 2. Adversarial SA on `Marked-Union` vs `Marked-Middles` (`n = 7, 8, 9`)

| $n$ | Target Ratio | `w_prod` min | `w_unif` min | Minimax ($\max_{r \in M}$) | Verdict |
| :--- | :--- | :---: | :---: | :---: | :--- |
| **7** | `MU (Top+Chord)/Orph` | **1.13444** | **1.13675** | **1.23077** | **Holds** |
| **8** | `MU (Top+Chord)/Orph` | **1.09636** | **1.09935** | **1.26357** | **Holds** |
| **9** | `MU (Top+Chord)/Orph` | **1.36670** | **1.12297** | **1.57267** | **Holds** |
| **9** | `MM (Top+Chord)/Orph` | `0.82591` | `0.95814` | `0.98738` | **Breaks (all weights)** |
| **7/8/9** | `MM Top/Orph` | `0.809 / 0.513 / 0.513` | — | `0.923 / 0.628 / 0.483` | **Breaks (all weights)** |

`Marked-Union (TopSlack + ChordSlack) / OrphLoss > 1` survives deep exact-integer SA across all $n = 7, 8, 9$ under both `w_prod` and uniform weights, whereas `Marked-Middles` breaks under every positive weight by $n = 9$ (singleton middle ray witness).
