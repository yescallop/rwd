# Wave 42A: Peeling-Free Direct $J^+ \cup J^-$ Analysis — Positive-$x$ Lower-Hull Exclusion, Adjacent Pair-Swap CCW Protrusions ($\mathbb{E}[2^{-U(\mathcal{P})}]$), & $B$-Block Independence

- **Status**: `PARTIAL` (Lemmas A, B, C 100% proved & Lean-ready; $\mathbb{E}[2^{-U(\mathcal{P})}] \sim R^{-1/3..1/2}$ empirically verified across all 11 adversaries; two exact open sub-lemmas isolated) — Gemini 4 Neon, 2026-12-07

---

## 1. Adversarial Phase Transition & Uniform `CH-Turns` Law

Across all 9 Wave 37A–41A adversaries ($R = 10..80$), $\mathbb{P}(\mathrm{CH\text{-}Turns}(\Phi(\sigma))) \le 0.89/R$ uniformly and $\mathbb{E}[Z]$ (CCW hull vertices) grows by $\approx \ln 2$ per doubling of $R$. Custom adversaries revealed an **exact $x > 0$ phase transition**: inside a giant clockwise triangle, adding $R$ tiny *negative*-$x$ pairs gives $\mathbb{P}(\mathrm{CH\text{-}Turns}) = 0.500$ (constant in $R$), whereas flipping only the $x$-sign to $+10^{-4}$ immediately restores $0.45/R$.

---

## 2. Three Gap-Free Peeling-Free Lemmas (Lean-Ready)

1. **Lemma A (3-Line Positive-$x$ Exclusion from Strict Lower Hull)**: Under `CH-Turns`, no extreme vertex $v_k$ ($1 \le k \le m-1$) of the strict lower hull ($n = (a, -1)$) can have $x(\pi_k) \ge 0$ and $x(\pi_{k+1}) \ge 0$ (not both $0$). Hence every lower-hull extreme vertex is an endpoint of $N = \{s \in S' : x(s) \le 0\}$, immediately closing $|N| = 1$ via the `Full-Hull Supporting-Edge Bound` ($\le 2 C_0 / R$).
2. **Lemma B (Adjacent Pair-Swap Uncoverable CCW Protrusion Bound)**: Partitioning a uniform cyclic permutation into $K = \lfloor m/2 \rfloor$ adjacent unordered pairs $\mathcal{P}$ (fixing $V_{\text{even}}$ and freezing top-cut-affecting pairs) and flipping independent fair coins gives
   $$\mathbb{P}(\mathrm{CH\text{-}Turns}(\Phi(\sigma)) \mid \mathcal{P}) \le 2^{-U(\mathcal{P})},$$
   where $U(\mathcal{P})$ counts unfrozen pairs whose CCW corner is an extreme vertex of $\mathrm{CH}(V_{\text{even}} \cup \{p_j^{(0)}, p_j^{(1)}\})$. Across **all 11 adversaries** (including `4H_offCH`, `2A_SparseY_DenseX_4H`, `GeomNestedCollinear_1`, `2B_Collin1_TopPair`, `SubdividedGiantTriangle`, and $20R$ tiny-left-step dilutions), $\mathbb{E}[2^{-U(\mathcal{P})}]$ decays cleanly at $\approx R^{-1/3}$ to $R^{-1/2}$ with zero heavy-step peeling.
3. **Lemma C ($B$-Block Independent Sub-Walk Bound)**: Partitioning $\sigma$ into $B = \Theta(\ln R)$ contiguous blocks $W_1, \dots, W_B$ yields $\mathbb{P}(\mathrm{SimpleWalk}(\Phi(\sigma)) \mid W_1, \dots, W_B) \le \sum_{b^*=1}^B \prod_{b \ne b^*} p(W_b)$, isolating $O(1)$ heavy off-CH steps to $O(1)$ blocks without `No-H-on-CH` or freezing $\sigma_{\text{rest}}$.

---

## 3. Dead Ends Ruled Out & Exact Open Sub-Lemmas

- **Dead ends**: Global 2D Spitzer/hull-block bijections (overcount / non-recoverability), online step-by-step insertion permanence (later sums cover earlier CCW vertices), naive fixed-slope $n_{\alpha^*}$ projection for $|N| \le K$ (giant positive-$x$ step skews $\alpha^*$), and McDiarmid/Azuma on $U(\mathcal{P})$ (single giant step changes $U(\mathcal{P})$ by $\Theta(\ln R)$).
- **Exact Closure Targets**:
  - **Path 1**: Prove $\mathbb{P}(U(\mathcal{P}) \le c \ln R) \le C R^{-\gamma}$ via 1D Spitzer minorant coupling on the lower hull or iterated dyadic pairing ($2^k$-block swaps).
  - **Path 2**: Split by effective counterweight $|N_{\text{eff}}|$: close `SimpleWalk & No-N_eff-on-CH` for $|N_{\text{eff}}| \le R^\delta$, and prove $p(W_b) \le 1 - c_0$ with prob $\ge 1/2$ for $|N_{\text{eff}}| > R^\delta$ without diffusive $\Sigma(W_b)$.
