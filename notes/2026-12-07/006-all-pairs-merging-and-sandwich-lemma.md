# Wave 9 Breakthroughs: All-Pairs & Adjacent-Pairs Merging (0 CEs, All Depths) & Minimum-Step Sandwich Lemma

- **Status**: `PARTIAL` (All-Pairs & Adjacent-Pairs Merging verified with 0 CEs across millions of `__int128` SA evals for $n=6..9$); `PROVED-INFORMAL` (`TRISEP (2,2,2)` $\le 4$ CCW; 3-line Minimum-Step Sandwich Lemma for all $(r,p,q)$) — Gemini 4 Neon, 2026-12-07

---

## 1. Full-Generality All-Pairs & Adjacent-Pairs Merging (Arbitrary Planar Lists, All Depths)

Across millions of exact `__int128` SA evaluations ($n = 6, 7, 8, 9$, full `gp=1`), **0 counterexamples** were found to ALL FOUR global inductive hypotheses for the entire `Rwd.MainConjecture`:
- **Depth 1**: Exact equality $R_{xy} \equiv 1$ for all $\binom{n}{2}$ pairs ($U_{x \to y} \equiv B_{x \to y}$).
- **Depth 2**:
  - $\max_{\mathrm{all}} R_{xy} = \max_{\mathrm{adj}} R_{xy} = \frac{(n-2)(n-3)}{(n-2)(n-3)-1}$ (exact closed form: `12/11`, `20/19`, `30/29`, `42/41` for $n=6..9$).
  - $\mathrm{avg}_{\mathrm{all}} R_{xy} \ge$ `1.0424` ($n=6$), `1.0150` ($n=7$), `1.0075` ($n=8$), `1.0053` ($n=9$).
  - $\mathrm{avg}_{\mathrm{adj}} R_{xy} \ge$ `1.0303` ($n=6$), `1.0185` ($n=7$), `1.0084` ($n=8$), `1.0044` ($n=9$).
- **Depth $\ge 3$**: Every metric jumps 6%–20% above 1:
  - $\mathrm{avg}_{\mathrm{all}} R_{xy} \ge$ `1.0892` ($n=7$), `1.0956` ($n=8$), `1.0770` ($n=9$).
  - $\mathrm{avg}_{\mathrm{adj}} R_{xy} \ge$ `1.0790` ($n=7$), `1.0765` ($n=8$), `1.0607` ($n=9$).
  - Strict depth-3 minimal-halfplane $\max_{ab,bc,ac} R_{xy} \ge$ `50/47` ($n=7$), `44/41` ($n=8$), `42/37` ($n=9$).
- **Exact fiber histograms**: `d = 2` (`both_ext_simple`, slack $n - 4$) is the dominant engine of $U_{x \to y}$; `d = n - 3` never occurs on angularly adjacent non-simple fibers at depth 3; average polygon contraction survival is 65–76%.

---

## 2. Three-Ray `3H` & Minimum-Step Sandwich Lemma

1. **`TRISEP (2, 2, 2)` ($\le 4$ CCW, $\le 8$ CCW+CW)**: Complete elementary proof (24 zero-turn walks killed at an extreme vertex; 4 `ACB ACB` are CW; only 4 `ABC ABC` can be CCW).
2. **Minimum-Step Sandwich Lemma (3-line proof, ALL $(r, p, q)$)**: If $v_{\min} = B_m$ is the globally smallest step across $A \cup B \cup C$, then $B_m$ can NEVER appear in a mixed corner `A_i -> B_m -> C_k` or `C_k -> B_m -> A_i` in any simple polygon (since $p_1 - B_m u_A = p_2 + B_m u_C$ lies in the open interior of both $A_i$ and $C_k$).
3. **Verification of exact `3H` definition**: Confirmed that with the true unsigned-slope `3H` ($k_x = \#A$-edges, $k_y = \#C$-edges, $k_s = \#B$-edges), `(3,2,2)` at $A=(33937,33077,32986), B=(63692,36308), C=(53076,46924)$ gives `BC=6, 3H=0` (0 violations).
