# Wave 57A: Exponent $-2/3$ Wall — Heavy/Light Split, SmoothDensity & Longer-Arc Obstructions

**Date**: 2026-12-08 (UTC+8)
**Track**: Track 3 (Breaking Unconditional Exponent $-2/3$)
**Status**: `NO-GO` for immediate Stage-3 formalization of $O(n^{-2/3-\varepsilon})$. Proved clean elimination of $J_{\text{heavy}}$ and short $r \ge 2$ chords, while isolating two concrete proof obstructions (`TinyTrim+OneGiantJ` longer-arc simplicity and `SmoothDensityAdversary`).

## 1. Positive Reductions (Mechanism 1)
Setting $t = \lceil n^{2/3-\delta}\rceil$, $h = \lceil n^{1/3-\delta/2} L^2\rceil$ ($\delta \in (0, 1/6)$) preserves `hd_le_t : d_max ≤ t` in `CenteredBridgeCube.lean` and drops Terms 1, 3, 4, 5 to $O(n^{-2/3-\delta/2} L^4)$. For Term 2:
- **Heavy endpoint elimination**: With $\alpha = n^{-1/3+\delta/2}$ and $|J_{\text{heavy}}| \le 3/\alpha = 3 n^{1/3-\delta/2}$, `LowDepth.card_exists_supportingChord_le` caps all supporting chords touching $J_{\text{heavy}}$ by $O(n^{-2/3-\delta/2} L)$.
- **Short $r \ge 2$ chords in $J_{\text{light}}$**: For $2 \le r \le n^{1/3-3\delta}$, requiring both endpoints in $J_{\text{light}}$ plus 1-sidedness of the complementary arc $B$ gives $O(n^{-1-\delta})$ unconditionally (no simplicity needed).
- **C++ verification ($N = 256 \to 512$, 8 families including `ParadoxAdv`)**: $\max_{j \in J_{\text{light}}} \Pr(\mathrm{simp} \land \neg H \mid E_j)$ decays cleanly (`0.0000` on 6/7 families at $N = 512$, $\Theta(1/m_J)$ on `ParadoxAdv`).

## 2. Two Concrete Obstructions Blocking Immediate $-2/3 - \varepsilon$ Closure
1. **Obstruction 1B (Longer-arc simplicity FALSE for $r \ge 2$)**: On `TinyTrim+OneGiantJ`, with probability $r/n$ the giant step $G \in J_{\text{heavy}}$ lands in $A$, leaving the longer complementary arc $B$ nearly $x$-monotone with $\Pr(B\text{ simple}) = \Theta(1)$ (`0.0825` at $N=256$, `0.0437` at $N=512$). Thus $r \in (n^{1/3-3\delta}, n/2)$ requires joint $A$-vs-$B$ crossings or a 2-endpoint $O(|J|^2/(nr))$ bound.
2. **Mechanism 2 Blocked (`SmoothDensityAdversary`)**: Placing $\approx n/r^2$ positive-$x$ steps at negative-slope rank $r \in [n^{1/2}, n/2]$ gives $B = \Theta(n^2 \ln n) \le 3 n^2 L$ while $|J(t)| = \Theta(n/t)$ and $k(t) = \Theta(t)$ for every trim level $t$, locking any adaptive single-cone choice at $\Theta(n^{-2/3})$.
