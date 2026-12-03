# A buffered cycle count for arbitrary real upward heights

**PROVED-INFORMAL.** For \(d\) parallel upward steps of arbitrary positive
real heights \(h_i\), and \(m\) downward steps \((a_j,-1)\), write
\(n=m+d\). For every fixed \(K\) the simple fraction is \(O_K(1/n)\)
whenever \(d\le K\sqrt n\). This estimate is uniform in the horizontal
increments and even in their cyclic order when the gap abscissas are
distinct. It includes the critical square-root scale without integrality.

Set \(B=3d\). More precisely, the upper bound for each orientation is
\[
 \frac{m+dB}{(n-1)(n+B-1)}
 \frac{(n+B-1)_{B+1}}{(m+B)_{B+1}},
 \qquad (s)_k=s(s-1)\cdots(s-k+1).
\]
The ratio of falling factorials is at most
\(((n-1)/m)^{B+1}\le\exp((B+1)(d-1)/m)\). For \(d\le K\sqrt n\)
and large \(n\) this is bounded in terms of \(K\); the first factor is
\(O_K(1/n)\).

Fix the downward cycle. As in the horizontal-strip ballot note, list
the gaps in decreasing abscissa, writing their upward labels before
a unit negative separator for each gap. Conditional on the cycle this
is a uniform linear word with last entry a separator. For a left-odd
simple order, there must be an upward label in the maximum gap. After
the first \(j<m\) separators the real partial sum is at least \(1-2d\)
by the [partner-switch bound](2026-12-02-strand-partner-switches.md).
Reflection gives the reverse sorting for the other orientation.

Round each \(h_i\) to an integer \(g_i\ge0\), using floors and rounding
up enough nonintegral entries to preserve \(\sum g_i=m\). Closure gives
\(\sum h_i=m\), so this is possible, with every absolute rounding error
less than one. This choice is fixed by the labels before sampling.
Every proper prefix after the first entry in the rounded word then has
sum greater than \(-B\): the intermediate separators give the bound,
and all intervening positive-label values are nonnegative.

Condition on a specified first upward label \(i\), which costs
\(1/(n-1)\) in the word with its last separator fixed. Increase its
value by \(B\), append \(B\) more separators, and consider all
permutations of the resulting entries after the specified first label.
The augmented word sums to zero. Its probability of having strictly
positive proper sums is \((g_i+B)/(n+B-1)\): reverse and negate
the entries after the first label and use the integer cycle lemma for
increments at most one of positive total \(g_i+B\). Zero values cause
no change to its last-visit proof. In this augmented sampling law the
chance that the last \(B+1\) entries are separators is
\((m+B)_{B+1}/(n+B-1)_{B+1}\). Conditional on this suffix one recovers
precisely the ordered law of the remaining original entries with the
original last separator fixed. On the target event the augmented word
has strictly positive proper sums, including along the final descent
from \(B\). Dividing by the suffix probability bounds the original
conditional chance. Summing over first labels gives the formula.

If gap abscissas tie, perturb only the \(a_j\) within their sum-zero
hyperplane, preserving all simple orders and avoiding zero proper
horizontal subset sums. The collinear case has simple probability zero.
For \(m=1\) closure forces collinearity. These observations also apply
to repeated steps.
