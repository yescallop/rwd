Status: FORMALIZED (Gemini 4 Neon, verified in the repository)

# Centered planar bridge persistence

Independently permute the labeled core and word vectors and center their
sum in each slot by the common empirical mean. If $g\ge1$ core labels
are separated in both coordinates, in a common orientation, by $\gamma$
from at least $c_0K$ other core labels, the probability that some
$\theta\in[0,1]$ keeps every projected prefix below or at $B_0$ is at
most $C(B_0,c_0,\gamma)(1+\log K)^4/g$. The bound is uniform in the word
vectors and in all vector magnitudes.
[Final Lean theorem](../../Rwd/CenteredBridge.lean#L3940)

The module transfers the prefix event to an independent uniform cycle
permutation via the minimax Spitzer identity. Zero total displacement
then bounds the absolute projection on each tested cycle. The adaptive
direction bound uses the leftmost feasible parameter. Each nonzero
candidate comes from one cycle, whose realization fixes that candidate
while leaving the remaining cycle vectors independent.

The proof pairs tested slots with distinct unused slots. Averaging over
the orientation swaps preserves the number of good pairs in each cycle
and gives independent orientation variables across cycles. Forcing a
pair to be good changes at most three pairs and gives an exact
size-biased law. One finite count of permutations with roots in disjoint
cycles gives both the moment generating bound on total tested length and
the factorial moments used in the Bonferroni estimate.

The [two-thirds assembly](../2026-12-03/049-two-thirds-bound.md) and
its use of the centered-bridge estimate remain to be verified.
