# An unconditional seven-twelfths power bound

**PROVED-INFORMAL.** For all $n\ge3$ and all closed planar lists,
\[
                  p^*(n)\le C n^{-7/12}(1+\log n)^2 .
\]
Thus every log-free exponent strictly below $7/12$ holds. We distinguish
whether the captured neighboring word of an exposed corner is empty.
The empty case has many possible pairs, but its weights are constant
and every pair uses a positive horizontal label.

Use Sections 1 and 2 of the [audit](2026-12-03-sub-sqrt-n-audit.md).
Write $d=O(\sqrt{n\log n})$ for the positive horizontal count,
$t=\lceil n^{7/12}\rceil$, $k=d+2t\asymp n^{7/12}$. The angular
chord costs $O(k^{-1}\log^2 n)$. Fix a retained unordered word
multiset, so $e=O(k^2/n)$, $D\le16\log n$. We count the other
alternative, a protected exposed pair $u\in C^-,v\in C^+$ in
counterclockwise traversal; reflection accounts for the other sense.

## A bound depending on the individual ranks

At each of the two actual endpoints of $I$, rank the labels within
each of $C^-$ and $C^+$ by decreasing absolute projection, starting
at rank one. Break ties deterministically. For each half of the
normalized parameter interval use its endpoint $i$ as in audit
Section 5. For a specified pair write $r$ for the rank, in its class,
of the endpoint label of larger absolute $y_i$ (either in a tie).
Conditional on adjacency, the central empty tag and a specified captured
neighboring tag, the cost for exposure in this half is at most
\[
                       C\frac{\log(2+r)}{\sqrt r}.                 \tag{1}
\]
Indeed at least $r-1$ other labels of this class have at least half
the pair span at $i$. Pair them with the opposite class (at least
$t-1$ residual labels). The matching computation in audit Section 5
gives mean $\gg r-1$ and variance $O(r)$, including odd sizes.
With probability $1-O(1/r)$ it produces $\gg r$ good differences
when $r$ is large. Apply the
[square-root persistence lemma](2026-12-03-square-root-projection-persistence.md).
Small ranks use the bound one. This argument includes a specified
empty neighboring tag: the other label next to that empty slot has
not been exposed.

## A corner with an empty neighboring word

It suffices here to require one specified neighboring gap empty,
in addition to the central one. For a fixed pair and side the joint
adjacency and tag cost is $e(e-1)/[k(k-1)^2]$. Sum (1) with the bound
$C\log(2+k)/\sqrt r$. Each protected pair contains a horizontal-positive
label because its cone contains a positive horizontal ray. There are at
most $d k$ pairs, but the following weighted count is smaller:
\[
              \sum_{\rm protected\ pairs} r^{-1/2}\le C k\sqrt d .
\]
To see this, charge to the larger endpoint in the specified projection.
If it is positive horizontally it has at most $k$ partners, and its
rank weight summed over the horizontal-positive labels in each class
is at most $\sum_{j\le d}j^{-1/2}\le2\sqrt d$. If it is negative
horizontally it has at most $d$ partners, and the rank sum over its
class is at most $2\sqrt k$. Since $d\le k$, both estimates suffice.
Include both halves, sides and orientations. This entire case costs
\[
            O\big((e/k)^2\sqrt d\,\log(2+k)\big)
          = O\big(k^2 n^{-7/4}(1+\log n)^{5/4}\big).                \tag{2}
\]

## Both outer words nonempty

Take $h=\lceil k^{2/3}\rceil$ and flag the top $h$ labels in each of
the four projection lists. If a flank is flagged, charge directly to
that label. Strict support of a specified original edge costs
$2/(n-1)$ by scalar root uniqueness. For non-support, delete the one
original label and consider the other $n-1$ single steps in periodic
order. At the specified flank the adjacent outer step is in the tail
since both outer words are nonempty. Thus the requisite slope test
holds by protection and the [unique-cut lemma](2026-12-03-unique-first-return-cut.md)
costs at most $1/(n-1)$. Use time reversal for an outgoing flank.
These original-step estimates are **unconditional**; sum them outside
the word conditioning, since the flagged labels are deterministic.
The cost is $O(h/n)$.

For two unflagged flanks (1) costs $O(\log(2+k)/\sqrt h)$ at either
endpoint. The corner rectangle forces capture by at least one
nonempty neighbor. With $w_{uv}^{\rm ne}$ its nonempty tag weight
the total is at most $(k-1)D/2$. Thus adjacency, emptiness and
capture, summed over pairs as in the audit, cost
$O(eD/k)$ before persistence. The total for this case is
\[
           O\big(h/n+(k/n)(1+\log n)^2/\sqrt h\big)
            =O\big(k^{2/3}(1+\log n)^2/n\big).                     \tag{3}
\]

At $k\asymp n^{7/12}$ the angular power and (2) are both $n^{-7/12}$.
The power in (3) is $n^{-11/18}$. Add the discarded $O(n^{-1})$,
use the perturbation from the audit and absorb bounded $n$. In particular
one explicit log-free version is $p^*(n)\le C n^{-29/50}$.

In this calculation the two entries to improve are the marked angular
chord and the adjacent empty slots. Even replacing (3) by zero makes
$k^{-1}$ and $k^2 n^{-7/4}$ meet at $k=n^{7/12}$. This is a limitation
of these upper estimates, not a lower-bound example for simple walks.
