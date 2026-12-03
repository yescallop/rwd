Status: FORMALIZED (Gemini 4 Neon). Verified in the repository.

# Finite two-dimensional minimax Spitzer identity

For any labeled planar vectors, the multiset of directional minimax prefix
maxima over linear orders equals the multiset of directional minimax
positive-part cycle sums over permutations. The theorem allows repeated
vectors, arbitrary total displacement, and even an empty input. Its two
corollaries count permutations at closed and strict real thresholds.
[Lean declarations](../../Rwd/MinimaxSpitzer.lean#L2630)

The map on generic tuples takes upper concave hull blocks at the leftmost
minimizing direction and turns the blocks into cycles. Local dominance of the
cycle function near that direction and convexity preserve both the value
and the leftmost minimizer. The proof recovers the block ordering from the
strictly descending means and the block starts from the strict prefix
inequalities. Lipschitz bounds transfer multiplicities to arbitrary tuples.

The closed threshold count supplies the finite distributional input of the
[centered-bridge draft](002-centered-bridge-persistence.md). The [centered-bridge persistence estimate](../2026-12-04/001-centered-bridge-formalization.md)
is now formalized. Its use in the [two-thirds assembly](049-two-thirds-bound.md)
still needs verification.
