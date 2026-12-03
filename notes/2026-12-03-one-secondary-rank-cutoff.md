# A single angular rank reduces the open band to constant-sized tails

**PROVED-INFORMAL.** Suppose each of $m\ge4$ rises exceeds the larger
of the drops of $t_1,t_2$, with $u$ the third descent. For a secondary
let $L,R$ count rising slopes strictly below and above its slope.
Then the exact bound $p(s)\le2/(n-1)$ holds if **either** secondary has
\[
                          2LR/(m-1)\ \ge\ 37 .
\]
In particular after generic perturbation a remaining counterexample
must have *both* secondary slopes within 36 labels of an end of the
rising slope order (possibly different ends). For sufficiently large
$m$ the sharper cutoff is 18 labels on the smaller side: at 19 the
display tends to 38, and it increases up to the median.

Fix the rising cyclic order and call the eligible moving secondary
$t_1$. Let $a$ be its number of bracket gaps. Fix the gap of $t_2$.
Of the $a$ brackets at most three are excluded by requiring distinct
nonneighboring gaps. Let $K$ remain, split by bracket direction.
The [moving-singleton count](2026-12-03-moving-singleton-defect.md)
allows at most $K+2$ preimages in total there, since each nonempty
direction class costs at most its size plus one. The saving from
the two-per-image budget is at least $K-2\ge a-5$. All other
nonneighboring placements cost at most their budget. Summed over the
$m$ choices for $t_2$, the saving is at least $m(a-5)$. The possible
surplus in the remaining $4m$ placements is at most $32m$ by the
[separated-gap proof](2026-12-03-separated-secondary-gaps.md).

Average the rising order: each strictly bracketing ordered pair is
adjacent with probability $1/(m-1)$, hence $\mathbb E a=2LR/(m-1)$.
This proves the assertion by the same factorial ratio. Horizontal
perturbation at fixed heights preserves all counted strict brackets
and every originally simple order. For distinct slopes, if the
smaller side has size $r$ then $2r(m-r)/(m-1)\ge r$. This proof
requires no information about the rank of the *other* secondary.
