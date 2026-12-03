# Exact segment checks of the run-reversal counts

**AUDIT AND OBSTRUCTION.** The map for three descending labels can
actually have **three** simple preimages on one labeled residual cycle
at exact depth three. The averaging over different placements in the
[three-descent theorem](2026-12-03-three-descents-tall-rises.md) is
substantive.

Use the integer labels in this order:

~~~text
u=(-38,-59), t1=(2,-2), t2=(-4,-2),
(-40,8), (-36,9), (-30,10), (33,11), (48,12), (65,13).
~~~

Closure holds and the minimum rise $8$ exceeds $D=4$. Each of
the three descending slopes lies strictly between each negative
and each positive rising slope. Matching the three descending
labels to disjoint pairs of opposite-sign rising slopes gives
three disjoint enclosing triples, certifying exact depth three.
Among the $8!$ full oriented cycles exactly $6048$ are simple.
The distribution on the $7!$ residual cycles is

| simple preimages | 0 | 1 | 2 | 3 |
|---:|---:|---:|---:|---:|
| residual cycles | 2228 | 44 | 2300 | 468 |

For each of the $5!$ fixed rising cycles there are $6\cdot7=42$
residual cycles. The largest simple count on one rising cycle is
$84$, attaining the two-per-image average there. To reproduce, root
the full cycle at label 0 and permute labels 1 through 8 after it.
For each simple order write its linear remainder $PMS$, with $P,S$
the initial and terminal strings of labels from $\{1,2\}$, and $M$
starting and ending with a rising label. Count the unrooted residual
image $\operatorname{rev}(P)\,M\,\operatorname{rev}(S)$, rooting each
image at its smallest label for the histogram.

For a separate check of
[the arbitrary-width vertical theorem](2026-12-03-dominant-drop-run-reversal.md),
take transverse steps $(12,-115),(4,-1),(2,-1),(-3,-1),(-7,-1),(-8,-1)$.
For $e=0,\ldots,5$, take $e$ zero tagged heights, then $5-e$ heights
starting at 11 and increasing by one, and a last height making the
sum 120. Loop over the $5!$ core cycles rooted at the first label
and the $6!$ height assignments. The numbers of simple left-odd
outcomes are respectively
\[
                 0,\quad 2880,\quad 3456,\quad 4176,\quad 5952,\quad 14400.
\]
The theorem's respective budgets are $2880e$. For every accepted
outcome the deleted preceding tag was empty, and the pair consisting
of the deleted tag and the tagged residual image occurred only once
at each $e$. The first nontrivial count verifies equality
$2880/86400=1/30$ for one empty gap with unequal widths. These
checks also cover endpoint ties in the segment tests.

Both enumerations used integer closed-segment intersection: overlap
both coordinate boxes, then require the two pairs of oriented area
signs to have nonpositive products. Count nonadjacent endpoint
contacts as failures, and reject adjacent collinear backtracking
by the dot product. Classify orientation by signed area only after
testing embeddedness. The inequalities in the mathematical proofs
use the odd side of a regular slice and do not require an area
formula for self-intersecting walks.
