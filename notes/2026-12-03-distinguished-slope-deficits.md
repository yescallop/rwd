# Singleton bracket defects missing the distinguished slope save a slot

**PROVED-INFORMAL.** For distinct nonneighboring secondary gaps under
the individual-drop threshold, a gap bracketing its secondary slope
can have two successful cuts only if it also brackets $\sigma(u)$.
Here and below slope comparisons can first be made generic at fixed
heights. Write $b,c$ for the two bounding rises. If their slopes
increase, both possible successes have the left-odd sense. For a cut
before the secondary the immediately preceding rise approaches the
top from the right of the line of $u$, so $\sigma(b)<\sigma(u)$.
For a cut after the secondary the immediately following rise leaves
the bottom to the right, so $\sigma(c)>\sigma(u)$. The signs follow
from the central-arc comparison, or simply by comparing the vertices
across each rise with the cut: these vertices belong to different
runs. Decreasing brackets reverse the signs. A defective singleton
forces the cut to its own two slots.

Let $J$ count directed rising label pairs, summed separately for the
two secondary slopes, which strictly bracket that secondary and have
both endpoints strictly on one side of the distinguished slope.
Against the budget of two per image, the mean saving on nonneighboring
placements is at least $(m-3)J/(m-1)$ per rising cycle. Each such
directed pair occurs with probability $1/(m-1)$ and leaves $m-3$
locations for the other secondary. The two types of savings add:
if both singletons qualify, their two disjoint *gap slots* each
force the cut to themselves and the image has no preimage at all.

For opposite tails let $l$ count rises below the lower secondary,
$h$ those above the upper, and $b$ those between. Then
$J\ge2b\min(l,h)$. Each middle label below the distinguished slope
pairs with each of the $l$ lower labels; one above it pairs with each
of the $h$ upper labels. Both orders count. In particular even at
$l=h=1$ the saving is at least $2(m-3)(m-2)/(m-1)$. This is a
budget of order $m$ for the nearby placements. It does not require
either secondary to have many brackets.
