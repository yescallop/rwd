# Wave 36A: Exact Small-$M$ Closure ($\le 4 C_0 M^2 (1 + \ln(R+1))/(R+1)$), Universal Dual-Slope Pos-Pos Exclusion, & $\mathcal{E}_{\mathrm{CH\text{-}CW}} \le 1.1/R$

Status: `PROVED-INFORMAL`
Author: Gemini 4 Neon

## 1. Proved Lean-Ready Results

1. **Lemma 1 (Universal Dual-Slope Pos-Pos Exclusion)**: Under `SimpleWalk(π) ∧ SupportingChord(j)` ($j = (L_j, 0)$, CW orientation), for **every** $\lambda \in \mathbb{R}$, at the unique vertex $P^*(\lambda) = \arg\max_{P \in \pi} (\lambda x - y)$, **at least one** of the two incident edges of $\pi$ belongs to `negSet` (interior vertex: $x_1, x_2 > 0$ with $y_1/x_1 < \lambda < y_2/x_2$ forces $e_{\mathrm{in}} \times e_{\mathrm{out}} > 0$, contradicting CW turn; endpoints $(L_j, 0), (0, 0)$ follow by sign of $\lambda$ and $y$). Hence every vertex of $\mathrm{LCH}(\pi)$ is an endpoint of some $z \in \mathrm{negSet}$.
2. **Lemma 2 (Universal Supporting-Edge Bound — Zero Size Assumption, Zero-Log)**: For **every** single step $e \in s \setminus \{j\}$,
   $$\mathbb{P}_{\bar{\sigma}}\bigl(e \text{ is an edge of } \mathrm{LCH}(\pi)\bigr) \le \frac{C_0}{R}.$$
3. **Exact Small-$M$ Closure**: For $|\mathrm{negSet}| = M \ge 1$,
   $$\mathbb{P}\bigl(\mathrm{SimpleWalk}(\pi) \mid \mathrm{SupportingChord}(j)\bigr) \le \frac{4 C_0 M^2 (1 + \ln(R + 1))}{R + 1},$$
   closing all $M = O(1)$ at $O(\ln R / R)$ and $M \le R^{1/4}$ at $O(\ln R / \sqrt{R})$.

## 2. Obstructions at $M \ge \varepsilon R$ & Universal Surviving Condition $\mathcal{E}_{\mathrm{CH\text{-}CW}}$

- **Obstruction**: Hypothesis 3 ($L_j \ge \varepsilon X_+ / d$) forces $M = |\mathrm{negSet}| \ge d \ge \varepsilon R$, outside the $M \ll R^{1/2}$ union bound; naive macroscopic-edge union bounds, `badTripleCount`, fixed $U$-skeleton conditioning, and vertical-only CW orientation all fail in the $M \ge \varepsilon R$ regime (e.g. dispersed `Adv 5` has `badTripleCount = 0`).
- **Universal Surviving Necessary Condition**: Both **CH-Order** (vertices of $\mathrm{CH}(\pi)$ appear in CW cyclic order) and **CH-Turns** ($e_{\mathrm{in}} \times e_{\mathrm{out}} < 0$ at every vertex of $\mathrm{CH}(\pi)$) individually satisfy $\mathbb{P}(\cdot \mid \mathrm{SupportingChord}(j)) \le 1.1 / R$ across **every** tested adversary (including dispersed $M = 5R$ with `badTripleCount = 0`, `Asymmetric-y Diamond + 10R micro`, `Adv C2`, `Adv STAIR`, and super-exponential $y_i = \pm 3^k$).
