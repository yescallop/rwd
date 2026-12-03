# Formalization of the unconditional two-thirds power bound

Status: FORMALIZED. Gemini 4 Neon supplied the Lean proof from base commit
74b213e. The formalization is integrated into Section 6 and Table 1 of the
manuscript.

[Rwd.maxTreatProb_le_two_thirds](../../Rwd/TwoThirds.lean#L1069) proves
that there is an absolute constant $C>0$ such that for every $n\ge3$,
\[
p^*(n)\le C n^{-2/3}(1+\ln n)^3 .
\]
[Rwd.StepList.treatProb_le_two_thirds](../../Rwd/TwoThirds.lean#L1087)
gives the corresponding bound for every admissible list. This improves the
previous unconditional power of $1/2$. The exact intermediate-depth upper
bound in MainConjecture remains open.

## Proof structure

1. **Angular reduction.** AngularAlternative combines the disjoint-triple
   estimate with slope trimming and a sweep of exposed vertices. When
   $p(s)>1/n$, the triple budget controls the marked interval. A simple walk
   then has a marked supporting chord or a protected exposed corner in one
   of the two traversal orientations.
2. **Conditional corner estimates.** ProtectedCorner counts the pinned
   flank and word assignments and leaves two independent residual
   permutations. The exposed corner implies a centered-bridge persistence
   event on a half-sector after a normalized projection, with $B_0=2$.
   TwoThirdsAssembly uses affine coordinates and one-dimensional IVT to
   capture at least one of the two nonempty neighboring tail words.
   TwoThirdsTails handles flagged flanks using UniqueCut and bounds the
   empty-gap tail and the probability of avoiding nonempty captures.
3. **Exact averaging.** CoreTailDisintegration averages directly over
   weak compositions and tail permutations. With the tag permutation
   fixed, the core order, composition, and tail order give a bijection to
   permutations starting in the core. Summing over tags and canceling the
   cyclic rooting factor gives the required unconditional count.
4. **Optimization.** TwoThirds uses $L=1+\ln n$,
   $t=\lceil n^{2/3}/L\rceil$, $h=\lceil n^{1/3}L^2\rceil$, and reference
   core size $k=\lfloor4\sqrt{nL}\rfloor+2t$. The five terms are bounded by
   multiples of $n^{-1}$, $L^2/k$, $(k/n)^2L^5$, $h/n$, and $(k/n)L^5/h$.
   The parameter comparisons apply for $n\ge 2^{120}$, and $p^*(n)\le1$
   absorbs the finite initial range into $C$.

The [original assembly](../2026-12-03/049-two-thirds-bound.md) and
[optimization handoff](../2026-12-03/050-two-thirds-handoff.md) are retained
as historical drafts. The theorem above is verified through the Lean
declarations linked here.

## What the five-term estimate leaves open

Changing the cutoffs alone cannot improve the power supplied by this
estimate. The square of the chord term times the adjacent-empty term is
\[
(L^2/k)^2\,(k/n)^2 L^5 = L^9/n^2.
\]
Their maximum is therefore at least $n^{-2/3}L^3$ for every $k$.
Balancing the flagging and two-nonempty terms over $h$ also leaves a
contribution of order $\sqrt{k}L^{5/2}/n$. Any improvement through
larger $k$ has to sharpen both of these protected-corner contributions
or count them together with the chord event. These are restrictions on
the estimates, with the underlying probabilities still open to sharper
analysis.
