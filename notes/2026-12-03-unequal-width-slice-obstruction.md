# A finite obstruction to counting unequal widths by vertical slices

**OBSTRUCTION.** In the three-ray model allow the three right steps to
be $(a,-a)$ and the three left steps $(-b,-b)$, with different positive
widths. The following lists give exact depth three:
\[
            a=(2,2,15),\qquad b=(7,9,3),\qquad
            h=(5,3,3,4,4),\qquad C_i=(0,2h_i).
\]
All three totals equal 19. There are three disjoint enclosing triples
and a functional isolating the right steps. Consider one traversal sense.
Condition on exactly one empty core gap and on its being at the minimum
abscissa. The other five gaps then receive one vertical label each.
Every core cycle has six distinct gap abscissas, since the possible
proper positive subsums of the $a$'s and $b$'s are disjoint. The minimum
condition has the same probability $1/6$ on each core cycle, so the
remaining sample consists of $5!\,5!=14400$ equiprobable outcomes.

The slice-area inequalities together with **every occupied switch
test** accept 2952 outcomes. This exceeds $14400/5=2880$, the budget
that would suffice to bound this class by $e/30$ conditional only on
the number $e=1$ of empties. All accepted outcomes also have their
maximum occupied. Full segment testing leaves 2336 simple polygons.
Thus it is the proposed sufficient counting estimate that fails.
The budget $e/30$ is motivated by $\mathbb E e=30/(n-1)$ for six core
gaps. A proof can also redistribute the budget across different values
of $e$.

Here are reproducible enumeration details. Write $w$ for the signed
core widths in cyclic order, $x_i$ for the abscissa just before step
$i$, and $H_i$ for its preceding gap mass in units of $h$. At a level
$X$, the total rightward distance traveled strictly to its right is
\[
 D(X)=\sum_{w_i>0}\max(0,x_i+w_i-\max(x_i,X)).
\]
The total leftward distance there is the same by projection and closure.
Thus the net vertical rise of the pieces to its right, in half-height
units, is $\sum_{x_i>X}H_i-D(X)$. The sum of the lengths of the odd
intervals of a regular vertical slice is twice this difference in the
left-odd orientation. Take limits from above in abscissa. The count
below even requires strict inequalities at all four intermediate gap
levels. On the intervals between consecutive levels the required
inequality follows by monotonicity, taking the limit toward the lower
endpoint. At an occupied switch, equality or a smaller mass than the
smaller width makes the sloping flanks meet.

~~~python
from itertools import permutations

widths = (2, 2, 15, -7, -9, -3)
heights = (5, 3, 3, 4, 4)
area = both = 0
for rest in permutations(range(1, 6)):
    w = [widths[i] for i in (0,) + rest]
    x = [sum(w[:i]) for i in range(6)]
    slots = sorted(range(6), key=x.__getitem__, reverse=True)
    levels = [x[i] for i in slots[1:-1]]
    demand = [sum(max(0, p + s - max(p, X))
                  for p, s in zip(x, w) if s > 0) for X in levels]
    for tags in permutations(range(5)):
        h = [0] * 6
        for i, j in zip(slots, tags):
            h[i] = heights[j]
        if any(sum(h[i] for i in range(6) if x[i] > X) <= d
               for X, d in zip(levels, demand)):
            continue
        area += 1
        both += all(w[i-1] * w[i] > 0 or h[i] == 0
                    or h[i] > min(abs(w[i-1]), abs(w[i]))
                    for i in range(6))
assert (area, both) == (3392, 2952)
~~~

For the last count, expand each accepted sequence into its eleven
segments by placing $(0,2H_i)$, when nonempty, before $(w_i,-|w_i|)$.
Reject when any nonadjacent closed segments meet, using overlapping
coordinate boxes and the two weak opposite-side determinant tests.
Adjacent segments already meet only at the join. All simple polygons
in this minimum-empty, maximum-occupied class have the left-odd sense.

The smaller-flank test at the bare minimum also retains all 2952.
Indeed with incoming and outgoing widths $a,b$, simplicity requires
the preceding mass to be $<a$ if $a<b$, or the following mass to be
$<b$ if $b<a$. In the first case examine the outgoing flank at the
starting abscissa of the incoming flank, and in the second examine the
incoming flank at the ending abscissa of the outgoing flank. For $a=b$
the two exterior masses must sum to less than $a$. Checking these tests
on the accepted orders changes neither count. In their expanded
eleven-step polygons even testing all pairs at cyclic index distance
two or three retains all 2952. Adding distance four leaves exactly
2336. Testing all pairs of sloping edges at arbitrary distance gives
the same 2336 on this instance. These last tests use the closed-segment
criterion above, so endpoint contacts count as failures too.

The [exchangeable strip demands](2026-12-03-six-variable-drops.md)
for common horizontal width use whole pairs of labels. With the widths
above, a single sloping edge can contribute to several consecutive
slice demands.
