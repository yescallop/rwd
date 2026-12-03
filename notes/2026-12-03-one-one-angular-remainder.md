# Only opposite ranks one and one retain a possible large-size excess

**PROVED-INFORMAL.** Under the individual-rise hypothesis, for all
sufficiently large $m$ the exact conjectured bound holds unless
exactly one rising slope lies below both secondaries and exactly
one lies above both (generic slopes). At exact depth three the
distinguished slope then lies between them. After reflecting to make
$w=f(t_1+t_2)>0$, the number of rises with positive transverse
increment $f(R)$ is also bounded by an absolute constant in any
remaining counterexample. In particular the [cubic error](2026-12-03-three-descents-cubic-error.md)
is only needed in an angularly sparse family.

By the cubic proof the only case to treat has bounded opposite
ranks $l,h\le36$. Its close-placement surplus is at most $2m+O(1)$
in every branch, with absolute constants. If either tail rank is
$2\le r\le36$, use that secondary as the moving singleton. On a
rising cycle with $a$ brackets, there are equally many of the two
bracket directions. If $a\ge4$ and the fixed other gap is not within
one of a bracket, all $a$ are eligible and each direction has at
least two. The [moving-defect lemma](2026-12-03-moving-singleton-defect.md)
then allows only $a$ successes, saving $a$. At least $m-3a$ fixed
gaps qualify. The probability $a=2$ is $m/\binom mr\le2/(m-1)$:
the $r$ rising labels in the tail form one run. Since $a\le2r$,
the mean saving is at least
\[
 m\,2r(m-r)/(m-1)-2m\Pr(a=2)-3(2r)^2\ \ge\ 4m-O(1).
\]
It covers the stated surplus. At ranks $l=h=1$, if $\sigma(u)$
were above the higher secondary, a slope cut just below that
secondary gives only one rising slope above the cut and one
descending slope below it, so depth is at most two. The lower case
follows by reflection.

For the last assertion use the last branch of the cubic proof;
its other branches satisfy the exact bound at large $m$. There are
only boundedly many exceptional seven-rise neighborhoods. At an
ordinary index consider the common-gap order $U,L$ in the notation
of the [close count](2026-12-03-middle-sector-close-crossings.md).
If it uses three slots, one successful cut is directly before the
pair. Except at a bounded number of indices that cut is left-odd:
two distant right-odd successes at that same exterior slot in
different placements would compare base coordinates as $F>G+w$,
$G>F$. At a left-odd success there, the last rise approaches the
top from the right, because after the initial two descents the
entire rest of the path rises strictly to the top. This requires
$f(R_i)<0$. For the reversed common-gap order the corresponding
necessary condition is $f(R_{i+1})<0$, apart from a bounded number
of indices (the reversed rising cycle is fixed as well).

Thus the combined surplus of the together orders is at most the
sum of these two negative-sign indicators per ordinary index, plus
an absolute constant after summation for exceptional indices. The
neighboring orders already have bounded total surplus on ordinary
indices. If $p_+$ rises have $f>0$, the total close surplus is
therefore at most $2(m-p_+)+O(1)$. The separated saving at opposite
ranks one and one is at least $2(m-3)(m-2)/(m-1)=2m-O(1)$.
This proves the bound on $p_+$. The remaining issue is the
constant discrepancy in this last comparison.
