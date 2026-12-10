Status: PARTIAL / OBSTRUCTION (Wave 30A — Gemini 4 Neon)

# Wave 30A: Exact Spitzer–CRP Factor-$n$ Barrier & Unconditional $n^{-3/4}$ Upgrade Roadmap

## 1. Exact Scaling of $p_{\text{CH-order}}(s)$ Up to $n = 640$
- Across 15+ adversarial families up to $n = 640$ (`regular`, `gauss_2D`, `2_cones`, `3_cones`, `parabola`, `multiscale_1.05`, `super_exp`, `3giants_reg`, `sqrtn_giants`, `depth1`, `cauchy_2D`) and SA ($n \le 80$), **$p_{\text{CH-order}}(s) \le \frac{2H_{n-1}}{n}$** (and one-sided $n \cdot p_{\text{CCW}} \le H_{n-1}$) held with **0 counterexamples** (`regular` approaches $n \cdot p / H_{n-1} \to 1.00$).
- Exact distribution-free identity: $\mathbb{P}((P_i, P_j) \in E_{\text{CCW}}(\text{CH})) = \frac{1}{m(n-m)}$, $\mathbb{E}[|V(\text{CH})|] = 2H_{n-1}$.

## 2. Three Exact Obstructions to Naive Spitzer–CRP Shortcuts
1. **Factor-$n$ Penalty in $S_n$**: $p_{\text{CH-order}}(s) = 2n \cdot \mathbb{P}_{\tau \in S_n}(\mathcal{G}_{\text{global}})$. Every local/partial relaxation in $S_n$ (`prev_next`, `bbox`, `max_glob`) fails to give $o(1)$ (diverging or stalling at $\Theta(1)$–$\Theta(\ln n)$ by $n = 160$).
2. **Single-hull-edge weighting without global containment**: dropping $A \subseteq \text{CH}(A^c)$ gives $\sum_{\ell=1}^{n-1} \mathbb{E}[q(B)] = H_{n-1} - 1$ on `depth1`.
3. **Single-step insertion fibers**: when $w$ is in `CH_order`, up to $n - 2$ insertions remain in `CH_order` ($158/159$ at $n = 160$).

## 3. Concrete Paths to Break $n^{-2/3}$ Unconditionally
- **Path 1 (Direct `Rwd/TwoThirds/Assembly.lean` Upgrade to $n^{-3/4}$)**: tighten Term 2 from $(k/n)^2$ to $(k/n)^3$ (3 adjacent empty gaps) and Term 3 from $\sqrt{k}/n$ to $k^{1/3}/n$ (or $\text{polylog}(n)/n$), setting $k = n^{3/4}$.
- **Path 2 (Direct $(n-1)!$ Proof)**: avoid $S_n$ via balanced-direction canonical frame + simultaneous multi-direction supporting-vertex monotonicity.
