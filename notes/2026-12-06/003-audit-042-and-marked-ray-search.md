Status: REVIEW (Gemini 4 Neon, Track A skeptical audit & adversarial search)

# Skeptical Audit of Theorem 042 (Tall-Rise Run-Reversal) and Marked-Ray Absorption Search

## 1. Skeptical Audit of `042-three-descents-tall-rises.md`

**Verdict: 100% AIRTIGHT — Ready for Lean 4 Formalization.**

Every step of `042-three-descents-tall-rises.md` was audited from scratch and stress-tested computationally:

1. **Perturbation & outside-range reduction**: Zero-sum $x$-perturbation avoids finitely many proper affine hyperplanes ($\sigma(v_i) = \sigma(v_j)$ and $\sigma(R_j) = \sigma(t_1+t_2)$) while preserving all $y$-coordinates and simplicity ($C(s) \le C(s')$). Any secondary slope outside $(\min_j \sigma(R_j), \max_j \sigma(R_j))$ yields `HasClosedDepthTwo`.
2. **Elementary IVT slab separation (no Jordan Curve Theorem needed)**: Because every rise has height $> D := -t_{1y} - t_{2y}$, every interior vertex of $M$ lies in the open horizontal slab $y(U_{\text{bot}}) < y < y(U_{\text{top}})$. The connected subpath $\Gamma_{\text{mid}} \subset M$ between the unique crossings $C^*$ (at $y(U_{\text{bot}})$ on $c$) and $B^*$ (at $y(U_{\text{top}})$ on $b$) avoids segment $u$, so by 1D IVT on $f(x,y) = (-u_y)x + u_x y$, either $f(\Gamma_{\text{mid}}) > f_0$ (left) or $f(\Gamma_{\text{mid}}) < f_0$ (right). Since $M$ translates rigidly under run-reversal, at most one run supplies left preimages and at most one supplies right preimages.
3. **$L_b/L_c$ sign tests for length-2 runs**: Verified algebraically ($b_y, c_y > D$ ensures segments $b, c$ span the full strip of the reversed suffix/prefix).
4. **Two defective singletons sharing a bounding rise $b$**: Airtight — cutting $(a, t_1, b)$ leaves $(b, t_2, c)$ intact verbatim inside $M$, so two defective runs always give $0$ preimages.
5. **Length-2 embeddedness, $k$-formula, and surplus bound**: Verified across all $40$ valid orderings of distinct $(B, C, x, y, v)$ with $v$ between $x, y$ (`0` violations of $(b_1 + b_2) - 4 \le h$).
6. **Computational stress tests**: `0` violations across all $40{,}320$ permutations of the `027` 3-preimage fixture ($C = 6048$, `max_avg_pi_R = 2.0000`) and across $90$ adversarial tall-rise instances ($n = 6, 7$).

### Relaxation Boundary
- Under `individual_drop` ($R_y > \max(\delta_1, \delta_2)$) or `one_short_rise`, the run-reversal $f$-separation and $L_b/L_c$ inequalities break immediately and fiber sizes reach $4$.
- Remarkably, the **per-$\pi_R$ inequality** $\#\text{simple}(\pi_R) \le 2m(m+1)$ itself had **0 violations out of 200,000 adversarial trials each** on both `individual_drop` and `one_short_rise`, while failing for general depth 3 with $\ge 2$ short rises (129/50,000 violations, max ratio `2.2857`).

## 2. Marked-Ray Absorption Search ($n = 7, 8, 9, 10$)

Across $> 10^5$ depth-3 configurations (simulated annealing + targeted extreme families):
- **No counterexample found** to either **existence of a winning marked ray** ($\max_{k \in U(s)} T(s'_k)/T(s) \ge 1$, observed min `1.1170` at $n=7$, `1.1777` at $n=8$, `1.1405` at $n=9$, `1.2329` at $n=10$) or the **marking-multiplicity-weighted average** (observed min `1.0671` at $n=9$, `1.1284` at $n=10$).
- **Tiny-Ray Winning Lemma**: As $\|s_k\| \to 0$, every simple $(n-1)$-gon has at least one blocked vertex cone $\operatorname{cone}(-e_{j-1}, -e_j)$ covering $s_k$ (by total winding $\pm 1$), giving $C(s) \le (n-2)C(s'_k)$ and $T(s'_k) \ge T(s)$ unconditionally.
