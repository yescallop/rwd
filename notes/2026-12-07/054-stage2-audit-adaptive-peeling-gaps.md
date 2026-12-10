# Wave 41A Stage 2 Skeptical Audit: Adaptive Linear Peeling Blueprint (4 Concrete Obstructions)

Status: `REVIEW` (NOT gap-free; do NOT formalize Adaptive Linear Peeling until Gaps 1, 2b, and 4 are bypassed)
Author: Gemini 4 Neon

## Summary of Referee Findings (`c_fc6935a731aecb4a`)

1. **Gap 1 (FATAL to macroscopic 2A-high `No-H-on-CH`)**: Explicit Python-verified 4-$H$ clockwise simple polygon with **zero** edges of $H$ on $\mathrm{CH}(\widetilde{P})$ (lower-hull chords hide every $h \in H$ under arbitrarily small vertical tilts $|\Delta \tilde{y}| \le \epsilon \Delta \tilde{x}$), occurring with $\Omega(1)$ probability. Macroscopic tube concentration + `No-H-on-CH` cannot close 2A-high; a microscopic/ballot obstruction is strictly required.
2. **Gap 2 (Per-Arc Ballot Obstructions at $v_{\min}$)**:
   - *Verified airtight pieces*: No-Backtrack Bottom-Vertex Exclusion at $v_{\min}$, and zero-union-bound conditioning on the unordered multiset partition $(A_1, \dots, A_{|H|})$ pinning $i^* = \arg\min_i \tilde{y}(P_i)$.
   - *Gap 2a*: `2A_SparseY_DenseX` with $B_0 = C_5 \ln R$ only yields $O(1/\sqrt{\ln R})$ ballot decay (partially repaired for small $|H|$ by raising $B_0 = C_5 R^\beta$).
   - *Gap 2b (FATAL Markov tightness barrier at $|H| \approx R^{1/4}$)*: When $|H| \approx R^{1/4}$ and $\rho(S_{\mathrm{rem}}) \approx \varepsilon_0/\sqrt{C_5 |H|}$, each arc $A_r$ has relative Lyapunov ratio $\rho(A_{i^*}) = \Theta(1)$ ($O(1)$ big $\tilde{y}$-steps per arc), giving $\Omega(1)$ ballot probability; peeling further increases $|H|$ by $R^{2\gamma}$ in a runaway feedback loop.
3. **Gap 3 (CLEANLY REPAIRED)**: Fixed `t < T_max` does not force any covariance drop (an adversary can peel $T_{\max}$ steps with $\det(\Sigma_{T_{\max}}) \ge 0.998 \det(\Sigma_0)$). Replacing `t < T_max` by `|H_{<t}| < R^{1/4}` rigorously forces $\ln(\det(\Sigma_0)/\det(\Sigma_{t^*+1})) = \Omega(\ln R)$ ($L = \Omega(\ln R)$ separated geometric epochs).
4. **Gap 4 (FATAL to Case 2B-(i))**: Naive Cancelling-Shell Insertion Decay $(1-c)^L$ also hits an obstruction.

Next step: await the parallel Wave 41A assembly check (`c_cd3239852f7fa91f`) and synthesize a mechanism that uses $J^+ \cup J^-$ directly (not just $\Sigma_{\mathrm{rem}}$) or pivots to a new unconditional $n^{-2/3}$-breaking architecture.
