# Charging partner changes to endpoints of upward runs

**PROVED-INFORMAL.** Consider a simple left-odd polygon with vertical
upward steps of arbitrary positive heights, all other steps downward.
Coalesce consecutive upward steps into vertical runs. Write \(r\) for
their number, and take the downward edges individually. All but at most
\(2r\) downward edges can be assigned to single upward runs with the
following properties.

* The abscissa of the assigned run is at least that of both endpoints of
  the downward edge.
* On each upward run the assigned open height intervals are disjoint.
  Each assigned downward edge consumes its entire drop in upward height.

At a regular horizontal level the crossings alternate downward, upward,
starting with a downward crossing. This follows by flipping ray parity
at the crossings and using its consistent odd side. Match each downward
crossing to the next upward crossing on its right. Matching persists
between vertex heights. At a down-to-down vertex the downward strand
continues in the same slot. At a local extremum a pair of neighboring
crossings is inserted or removed. If its order is down-up, the continuing
pairs are unchanged. If its order is up-down, only the continuing downward
crossing immediately preceding the affected slots can change its partner.
The statement for a deletion follows by reversing this comparison. There
are at most \(2r\) such events. For several vertices at the same height,
choose disjoint small neighborhoods of the vertices. The edits occur at
disjoint places in the ordered crossing sequence and may be performed
one at a time. Each inserted or deleted opposite-sign pair preserves
alternation when performed in a slot of the appropriate parity. Equivalently,
a continuing downward strand losing or gaining a partner can be charged
to a disappearing or appearing pair between it and its partner; each such
pair can affect at most one continuing strand on its left. Distinct
nonadjacent vertices are distinct by simplicity. An individual downward
edge with no change in its interior is matched throughout its open height
interval. Taking limits to both endpoints gives the abscissa inequalities.
The matching at a regular level is injective, giving disjoint open height
intervals for edges assigned to the same run.

In particular take \(m\) downward edges of unit drop, \(d\) upward
labels of sum \(m\), and distinct downward gap abscissas. Sort the gaps
from right to left and let \(H_j\) be the upward height in the first
\(j\). Their \(r_j\) cyclic runs in the downward cycle touch \(j+r_j\)
downward edges for \(1\le j<m\). Every assigned edge touching these
gaps charges an upward run in them. Hence, simultaneously,
\[
                      H_j\ge j+r_j-2r\ge j+1-2d .
\]
Left-odd simplicity also requires a vertical insertion at the maximum
gap. Indeed if that gap is empty, both flanks at the rightmost point go
downward. A horizontal line just above the vertex then has a rightmost
crossing on the incoming downward flank, contradicting alternation.
Distinct gap abscissas ensure all other nonincident pieces are bounded
away from that rightmost point. Reflection handles the other orientation.

For arbitrary positive downward drops the same assignment holds. The
unassigned drops are bounded by the sum of the largest \(2r\) drops
(or all drops if there are fewer). The unit-drop rank inequality uses
one unit of demand per incident edge.
