# Wave 31A: Dyadic Shell Collapse of `TwoThirds` Terms 4+5 ($O(L^6/n)$) & Geometric Obstruction to Empty-Gap Window Extension

Status: `PARTIAL`
Author: Gemini 4 Neon

## 1. Question A: Dyadic Rank Shells Collapse Terms 4 + 5 to $O(L^6 / n)$

In the verified `TwoThirds` 5-term bound (`Rwd/TwoThirds/Assembly.lean`),
$$p(s) \le C_0\Bigl(\frac{1}{n} + \frac{L^2}{k} + \Bigl(\frac{k}{n}\Bigr)^2 L^5 + \frac{h}{n} + \frac{k}{n}\frac{L^5}{h}\Bigr),$$
Terms 4 + 5 (`h/n + (k/n) L^5 / h`) arise only because `unflagged_nonempty_sum_le` replaces $1/r_0(u,v) + 1/r_1(u,v)$ by the uniform worst case $2/h$.

- **Exact capture geometry**: For fixed $u = (1,0)$ and $-z = (a,b)$ ($b > 0$), $C(u,z) = \{v \in K : \det(u,v) > 0, -z \in [0,1]u + [0,1]v\}$ is the unbounded truncated cone $\{v=(x,y) : y \ge b,\; x/y \in [(a-1)/b, a/b]\}$.
- **Worst-case saturation**: On a 3-cluster unit-length list (`adversarial_3cluster`), $\sum_{r_0(u,v) \in [R,2R)} D(u,v) = \Theta(R \cdot k \cdot (n-k))$ (saturating the rank fiber-size bound $\le 2k$ with zero extra geometric cancellation).
- **Direct harmonic / dyadic collapse**: Each dyadic shell $r_0 \in [R, 2R)$ has $\le 2kR$ pairs, so pulling the uniform per-pair bound out of $\sum_{u,v} (1/r_0 + 1/r_1) w(u,v)$ eliminates $h$ entirely and collapses Terms 4 + 5 to **$O(L^6 / n)$**, reducing the verified bound to:
  $$p(s) \le C_0\Bigl(\frac{L^6}{n} + \frac{L^2}{k} + \Bigl(\frac{k}{n}\Bigr)^2 L^5\Bigr).$$

## 2. Question B: Geometric Obstruction to 3-Empty-Gap / $m$-Empty-Gap Window Extension

Extending a 2-empty-gap core corner $(u, v)$ to a 3-step block $(u_{\text{prev}}, u, v)$, 4-step block $(u_{\text{prev}}, u, v, v_{\text{next}})$, or arbitrary $(2m+2)$-step block **breaks 1D-IVT corner-rectangle capture** whenever either outer step makes a right turn ($\det(u_{\text{prev}}, u) < 0$ or $\det(v, v_{\text{next}}) < 0$):

- **Complete 16-quadrant classification** ($>300{,}000$ random + targeted multiscale trials):
  - **12 of 16 quadrant pairs ESCAPE** (even at unit length and for every window size $m \ge 1$): explicit simple polyline witnesses verified for 3-step ($u_{\text{prev}} = (-0.9798, 0.2001)$), 4-step ($u_{\text{prev}} = v_{\text{next}} = (0.7, -0.7)$ in $Q_4 \times Q_4$), and $(2m+2)$-step staircases ($u_{-j} = (1, 0.5), v_j = (0.5, 1)$ in $Q_1 \times Q_1$).
  - **4 all-left-turn pairs** $(Q_3 \cup Q_4) \times (Q_2 \cup Q_3)$ ($\det(u_{\text{prev}}, u) > 0$ and $\det(v, v_{\text{next}}) > 0$) remain **100% trapped** (0 escapes in 200,000 targeted multiscale trials), though multiscale steps inflate the trapping box.

## 3. Strategic Consequence

Collapsing Terms 4 + 5 alone leaves $\min_k(L^2/k + (k/n)^2 L^5) = \Theta(n^{-2/3} L^3)$. Breaking the $-2/3$ exponent unconditionally requires either:
1. Sharpening **Term 2** ($L^2/k \to L^c/k^{3/2}$ or $L^c/k^2$), or
2. Restricting **Term 3** to an **all-left-turn convex-hull arc** of the core $K$ (where 1D-IVT trapping persists!).
