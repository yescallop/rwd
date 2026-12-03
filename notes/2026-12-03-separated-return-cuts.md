# A product estimate for separated first-return arcs

**PROVED-INFORMAL.** Fix distinct labels $u_1,\ldots,u_r$ in a
general-position closed list. At each one require the exposure-free
cut test on its predecessor, the label itself and its successor.
For a supporting success take the witness arc to consist of the label
alone. For a nonsupporting success take the label and its two adjacent
arms up to their first returns to its axis, rounding out to whole
steps. Use the transverse sign positive on the successor. These arcs
and the first returns are computed in the actual simple polygon.

On the event of simultaneous success with disjoint arcs, let $g_i$
count the unused steps in the cyclic gaps between successive arcs,
taking them in cyclic time order. Set the product to zero off the event.
Then for $n\ge 2r$ and $n-r\ge2$,
\[
            \mathbb E\prod_{i=1}^r g_i
            \ \le\ 2^r\,{(n-r)_{\underline r}\over(n-1)_{\underline r}}
            \ \le\ 2^r .
\]
For prescribed transverse signs replace $2^r$ by one. In particular,
two specified nonsupporting flanks with at least $\eta n$ steps in both
gaps cost at most $4/(\eta n)^2$. The length condition is on the gaps
between the return arcs, which may extend well beyond the flank labels.

## Uniqueness on a linear segment

Fix a linear string of residual steps and the label $u$ to insert in it.
The exterior string may vary arbitrarily between candidate completions.
For a fixed sign there is at most one insertion slot admitting a simple
completion with its witness arc inside this linear segment.

In fact the transverse coordinate is unchanged by inserting $u$.
A supporting success is a minimum of this coordinate among the residual
vertices in the segment. Those vertices have distinct transverse
coordinates when the segment excludes another label besides $u$,
by the proper-union general-position assumption. For a nonsupporting
success the first-return proof gives two visits to the same planar
point in the string with $u$ deleted. Strictly between their times
lies the cut $t$. Every point between the visits, including the visits
themselves, has abscissa greater than $x(t)$ except at $t$ itself.
The visits lie on the two arms of the designated witness. Any new slot
outside the open interval between them leaves the repeated point on
the same uninterrupted piece, in every completion. An insertion at one
of the visits also leaves the closed subpath between the visits intact.
Thus a different successful slot would have to be higher than $t$.
Two nonsupporting candidates give contradictory inequalities. A supporting
candidate cannot be higher. All coordinates in this comparison belong
to the same fixed linear string, up to a common translation.
[Single-cut contact argument](2026-12-03-cut-without-exposure.md)

## Counting with random separators

Delete all $r$ labels, fix the oriented residual cycle and choose $r$
distinct residual labels uniformly as separators. Between successive
separators are $r$ linear strings. A cut immediately after the first
separator or immediately before the next is allowed, including the
single slot between consecutive separators. In any completion for which
each gap between witness arcs contains a separator, each string contains
one insert and its entire witness, with the separators excluded. There
are at most $r!$ assignments of the labels to strings and, by linear
uniqueness, at most $2^r$ choices of slots for each assignment, even
allowing the other strings to change. For fixed residual cycle there
are $(n-1)_{\underline r}$ equally likely full completions, by successive
insertion. This denominator includes multiple insertions into a single
original slot.

Conversely, for a given successful full cycle there are precisely
$\prod_i g_i$ separator subsets placing one label in each gap. Choosing
the subset independently of the original cycle among the $n-r$
residual labels and comparing the two counts gives the inequality.
For fixed finite candidate sets $F_i$ one can sum the bound over all
distinct choices $u_i\in F_i$.

This permits multiplication for interior cuts with separated witnesses.
Adjacent protected flanks in the known order-$1/n$ obstruction have
zero separating gap. An unconditional power gain still requires an
estimate for clustered or long return arcs, or a geometric argument
producing separated witnesses.
[Joint-flank example](2026-12-03-joint-flank-obstruction.md)
