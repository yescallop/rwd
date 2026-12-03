# The leading constant survives a sublinear number of arbitrary short rises

**PROVED-INFORMAL.** Take three descending labels $u,t_1,t_2$ and
$m\ge4$ rising labels. Let $q$ rises have height at most the **larger**
secondary drop, so the other $t=m-q\ge2$ exceed that drop. Then
\[
 (n-1)p(s)\ \le\ 2+
 4\left(3+\frac{2(m+1)}{t+1}\right)
 \left(\frac4{m+1}+\frac{4q}{m}\right),\qquad n=m+3 .
\]
In particular $p(s)\le(2+o(1))/(n-1)$ when $q=o(m)$. None of
the rises need exceed the combined secondary drop. If $q$ is fixed
the excess above the conjectured bound is $O_q(n^{-2})$.

Delete $u$ without reordering. Call the $t$ qualifying rises long.
Use the uniform residual cycle. Its mean number of successful
insertion slots, divided by $n-1$, gives $p(s)$.

First suppose the two secondary gaps are distinct and nonneighboring
and the two flanking rises of *each* secondary are long. Every
contiguous residual substring containing a rise has positive height.
If it contains one secondary, inclusion of any rise requires at
least one of that secondary's immediately adjacent long labels. If
it contains both, their separating run contains two distinct long
labels. Therefore the middle-arc and singleton-run arguments of the
[separated-gap proof](2026-12-03-separated-secondary-gaps.md) apply.
All vertices of other runs lie strictly in the height band and each
singleton's actual flanks cover its drop. The residual cycle has
at most two successful slots. The slice sign can also be read just
above the bottom, since the central arc has no further returns there.

For any placement a cut having two long rises before encountering
the first secondary in each direction needs strict global support:
all proper prefixes and suffixes of its residual period have positive
height. There are at most two such successful slots. For a uniform
residual cycle let $X$ count the other slots. Let $E$ denote failure
of the preceding separated long-flank hypotheses. Thus the number
of successful slots is at most $2+{\bf1}_E X$.

Condition first on the positions of the two secondary labels relative
to the numbered rising gaps, independently of the rising label order.
On either side of each secondary, scan out to the second long rise.
The number of slots this can charge to $X$ is at most the number of
rising positions scanned, plus two for secondary positions. Every
slot counted by $X$ is covered by at least one of the four scans.
The expected number scanned among the rises is $2(m+1)/(t+1)$:
the $t$ long positions are a uniform subset and the $t+1$ intervening
short counts are a uniform weak composition in this linear scan.
Even if one specified rising position is conditioned to be short,
deleting that position and adding one to the scan bound gives at
most $1+2m/(t+1)$. Thus under either conditioning the expected $X$
is at most $4(3+2(m+1)/(t+1))$.

The same-gap or neighboring-gap placements have probability
$4/(m+1)$, independent of the rising order. Conditional on any
fixed placement, at most four specified flanking rising positions
can be short, each with probability $q/m$. Use the preceding
conditional bound on $X$ for each such event, then a union bound
on their weighted counts. This proves the inequality without an
independence assumption on $E$ and $X$. If desired, at generic
slopes the right side may be reduced by
$2N/[m(m+1)(m-1)(m-2)]$, where $N$ counts directed quadruples
of distinct **long** rises bracketing the respective secondary
slopes. These placements lie outside $E$ and force two incompatible
singleton defects. Horizontal perturbation at fixed heights handles
ties while preserving the strictly counted quadruples.
