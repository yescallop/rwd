# Equality at both ends of the dominant-drop gap count

**PROVED-INFORMAL.** This gives the typeset equality statement from the
initial one-empty checkpoint. In the
[dominant-drop theorem](2026-12-03-dominant-drop-run-reversal.md), fix
$k\ge3$ transverse steps including $u=(a,-H)$ with $a>0$, and fix any
attainable multiset of positive vertical gap heights and zeros. For
generic widths with the drops and closure fixed, the conditional
simple probability in each sense is **exactly** $e/[k(k-1)]$ at
both $e=1$ and $e=k-1$. For six transverse labels this gives $1/30$
and $1/6$, respectively.

For $e=1$, necessity for the left-odd sense requires the gap before
$u$ to be empty, which costs $1/k$. Conditional on that event, pair
each remaining upward string with the transverse step immediately
after it, and delete $u$. Conditional on the paired cyclic order the
root is uniform among $k-1$ blocks. The total displacement is $-u$.
For $f(x,y)=Hx+ay$, root at the unique minimum of the block-boundary
values. The proper block boundaries then have $f>f(0)$ relative to
the starting point $0$. Within each block the vertical strictly
increases $f$ and the final transverse step is linear, so its open
path stays strictly on that side as well. The complete residual path
is embedded: consecutive downward pieces have disjoint height ranges,
since the intervening rise exceeds the sum of all secondary drops.
Nonconsecutive upward strings likewise have disjoint height ranges.
Consecutive strings lie on distinct vertical lines and each downward
piece meets its incident strings only at their joins. Every nonincident
mixed pair is separated by its height range. Closing with $u$ gives
a simple left-odd polygon. The upper bound already proved shows this
one successful root supplies the whole conditional probability.

The width exceptions for the chosen multiset are finite proper affine
hyperplanes: equating two block-boundary values involves a proper
nonempty subset of the secondary widths, and varying one member
against one nonmember preserves their total. The widths may also
be chosen nonzero. Thus all attainable multisets work simultaneously
for generic widths. At $e=k-1$ the unique upward string closes a
strictly descending path, and the two horizontal excursion roots
give one success per sense among $k$ gaps, as in the
[two-occupied-gap count](2026-12-03-two-occupied-gap-budget.md).
Reversing the order gives the same one-empty equality in the other
sense. The main theorem gives the weak upper bound at nongeneric
widths as well.
