# Final audit and optimized unconditional bound

**PROVED-INFORMAL.** There is an absolute constant $C$ such that every
closed labeled planar list of length $n\ge3$ satisfies
\[
                  p(s)\le p^*(n)\le C n^{-2/3}(1+\log n)^3 .
\]
In particular this verifies the original $n^{-1/2-1/20000}$ claim at
the informal level. The endpoint $2/3$ carries a logarithmic factor.

## Final choice of parameters

Write $L=1+\log n$. The proof of the
[two-thirds estimate](2026-12-03-two-thirds-bound.md) gives, before
choosing the trim $t$ and rank cutoff $h$,
\[
 p(s)\le C\{n^{-1}+L^2/k+(k/n)^2L^5+h/n+(k/n)L^5/h\}.
\]
This uses $k=d+2t\asymp t$, $t\gg\sqrt{nL}$, $k^2/n\gg L$,
$k=o(n)$ and $1\le h=o(k)$. In particular neither parameter needs
to be a pure power. Take
\[
       t=\lceil n^{2/3}/L\rceil,\qquad
       h=\lceil n^{1/3}L^2\rceil .
\]
The angular-chord and adjacent-empty terms are each $O(n^{-2/3}L^3)$.
The two nonempty-neighbor terms are each $O(n^{-2/3}L^2)$. All the
hypotheses hold at large $n$, with small $n$ absorbed in the constant.

## Short proof route and the audit exceptions

1. Use the verified trunk's perturbation, depth and triple bounds,
   then the angular sweep, tagged gap tests and finite minimax identity
   in the [end-to-end audit](2026-12-03-sub-sqrt-n-audit.md). Use the
   actual interval endpoints for interpolation. The two inside sweep
   tangents leave uncovered slivers and cannot give the claimed signs on
   all tail labels. Complementary subset sums must be exempted from
   general position.
2. Use the [unique first-return cut](2026-12-03-unique-first-return-cut.md)
   for a large flank with nonempty outer neighbors. The incipient crossing
   in the periodic lift traps every admissible cut in an interval whose
   strict minimum abscissa is the specified cut. This replaces both
   the width-subsequence estimate and the mirrored strict-persistence
   estimate on this branch.
3. Use [centered bridge persistence](2026-12-03-centered-bridge-persistence.md)
   on the entire arc left after pinning a captured word and the two
   flanks. Closure forces absolute small-ball constraints on the tested
   cycles. Reserving untested slots makes exactly the signs used on
   different tested cycles independent. Sum by the two endpoint ranks
   as in the [two-thirds proof](2026-12-03-two-thirds-bound.md).
4. The auxiliary alternating-chord proof assigns a spurious strict test
   to a repeated endpoint of an empty word. An explicit convex pentagon
   gives conditional probability $1$ where that proof uses $1/2$.
   A replacement argument gives the same harmonic order with coefficient
   $56$ in place of $16$. Its exact original numerical constant is
   unverified. This auxiliary bound is dispensable throughout the route
   above. [Counterexample and repair](2026-12-03-alternating-endpoint-audit.md)

## Rechecks and the next mathematical target

The [return-cut check](2026-12-03-unique-first-return-cut.md) includes
cycles with several embedded open cuts. Additional exact Python checks
compared the two centered minimax distributions on all $24$ word
pairings and all $24$ orders for each, using core vectors
$(4,8),(-5,-1),(-8,9),(2,-3)$ and words
$(99,-25),(-9,-12),(7,57),(-31,2)$. The check multiplied by four
when centering, then evaluated affine-line intersections as rational
numbers. Enumeration on $K=3,\dots,8$ also recovered
$\mathbb E\binom Ni=(\sum_{j=a}^b1/j)^i/i!$ whenever $ib\le K$ for
the tested bands $a=1$, $b\le\min(3,\lfloor K/2\rfloor)$. Enumerating
seven-step orders with four core labels confirmed the independent
residual core and word assignments for an empty and a nonempty pinned
neighbor. These checks supplement the finite counting proofs.

**OBSTRUCTION to improving the rank power alone.** In the centered
lemma take both coordinates equal, half the core labels near $+1$,
half near $-1$, total zero, all words zero, and perturb the scalars
within closure to remove proper zero subset sums. The separation
parameter is absolute and $g=K/2$. Each cyclic order has a unique
strict maximum, so exactly one of its $K$ roots has every prefix
nonpositive. It passes the fixed positive buffer as well. Thus a
uniform cost $O(g^{-1-\epsilon})$ for that lemma is impossible.

A next target is a joint count at a protected corner with *two*
nonempty outer neighbors: on the same polygon, deleting either flank
yields the corresponding unique-cut or supporting-edge constraint.
The present bound charges a single large flank or runs the rank test
on one residual bridge. An improvement here would address the
$\sqrt{k}/n$ power in that branch. A power beyond $2/3$ would also
need to address the angular-chord and adjacent-empty branches.
