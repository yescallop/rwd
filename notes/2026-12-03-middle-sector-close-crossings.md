# Crossing the incoming rise in a middle-sector cluster

**PROVED-INFORMAL.** Take the individual-drop regime with $m\ge6$.
Use the transverse coordinate $f=(-u_y)(x-\sigma(u)y)$, and denote
the lower and upper secondary slopes by $L,U$ (also denoting their
labels). Assume $\sigma(L)<\sigma(u)<\sigma(U)$ and
$w=f(L)+f(U)>0$; reflection gives the opposite sign. Consider a
close placement with the surrounding seven rising slopes strictly
between the secondary slopes and each surrounding rise satisfying
$|f(R)|<w/4$. In particular $f(L)>w$ and $f(U)<0$.

**Together placements.** Either secondary order admits at most
three successful cuts under raw deletion. In the order $U,L$, look
backward from the start of the descents along the preceding two
rises. Their graph of horizontal position spans the full secondary
drop $D$. Just after starting, $U$ is strictly left of this graph
at equal height, by its higher slope and downward motion. At the
bottom, the pair's transverse displacement is $w$ while the
incoming graph has displaced by at most $w/2$ in absolute value.
Thus the descending path crosses the incoming graph again. It
cannot do so in the open first edge since all the rising slopes are
below $\sigma(U)$. To break this contact, the cut must occur after
the contact on one of the preceding two rises and before the contact
on $L$. There are at most three slots. Reversing edge order gives
the outgoing version for $L,U$. The argument counts closed-segment
contacts, with cuts at endpoints still subject to simplicity.

**Neighboring gaps.** Write $A,U,B,L,C$ for the rises $A,B,C$ and
the intervening secondaries. Call the start of $U$ slot zero and the
end of $L$ slot three; the two internal slots are one and two.
If slot zero gives a left-odd success, the **entire residual image**
has at most two successful cuts of either sense.

To see this, start the residual at slot zero at height zero. Step
$B$ crosses level zero left of the starting point, since its slope
is below that of $U$ and its rise exceeds the drop of $U$. If
$B_y\ge D$, this is the last zero when $B_y>D$, contradicting
the left-odd central-arc sign. In the equality case use the argument
below at level zero: the end of $L$ has positive transverse
displacement and cannot be reached along the early arch on the left
without hitting $u$. More explicitly, this arch above zero stays
below $H=-u_y$, as there remain at least two full rises.

If $B_y<D$, the arch from that crossing on $B$ to the next zero on
$L$ stays left of the line of $u$, by simplicity in the open band.
The latter zero is strictly left of the start of $U$, since a repeat
of the bottom vertex would also fail. At the end of $L$, of height
$B_y-D<0$, the transverse displacement is $w+f(B)>3w/4$.
Rise $A$ covers the small interval $[B_y-D,0]$, since
$D-B_y<\min(\delta_1,\delta_2)$. Its transverse displacement there
from slot zero has absolute value below $w/4$. Thus $L$ crosses $A$
in the open height interval. Any successful cut lies in slots
zero, one, or two. The two internal slots require strict support:
a nonpositive-height end piece uses only one secondary and rises
between the secondary slopes, by the
[interior-slot test](2026-12-03-centered-secondary-clusters.md).
Neither internal slot is a transverse maximum: slot one is below
zero in $f$, and slot two lies below slot three by $f(L)>0$.
At most one can be the strict minimum. This proves the claim.

Slot three in this ordering, if right-odd and simple, is necessarily
supporting. All noncentral vertices can only be in the terminal
part near the two descents, since the forward path starts with at
least two rises. The possible terminal vertices at or above the top,
and any vertices after its first visit there, lie in the cluster or
on or after the single rise $A$: the substring from the start of
$A$ to slot three has positive height because it contains $A,B$.
Measured from slot zero in the lift, slots zero and one and the
start of $A$ have $f\le w/4$, below slot three; slot two is below
slot three by $f(L)>0$. Linear interpolation and the central-arc
sign therefore give support. Reversing full edge order interchanges
left-before and right-after and applies these statements to $L,B,U$.

All slots outside the four displayed cluster slots in a neighboring
placement are between rises and require support: any proper prefix
or suffix contains a rise, and one containing both secondaries
includes both its initial (or terminal) rise and the intervening
one. The two internal slots also require support as above. Hence a
neighboring image costs at most two unless there is a left success
at slot three or a right success at slot zero. These last two
exceptions are rare **over a whole fixed rising cycle**. For either
fixed ordering, take a set of indices at cyclic distances greater
than eight from each other, with a left success at slot three.
For two such placements in forward order, write $F,G$ for the
unadjusted coordinates of their corresponding base gaps after $B$
on the rising-only lift (of period $-w$ in $f$). At the first
placement compare its cut $F+w$ to the distant vertex $G+w$,
and at the second compare $G+w$ to $F$. Both comparisons are
strict with the cut smaller, impossible as $w>0$. For a right
success at slot zero compare base gaps before $B$; the two tests
are $F>G+w$ and $G>F$, again impossible. Distant vertices are
central because two rises intervene on each side. Consequently
each type of exceptional success is confined to at most 17 indices
(within distance eight of one occurrence). This leaves the leading
local surplus on the two together orders, at most two above their
combined budget of four. The conclusion here only covers the
indicated middle-sector, small-projection neighborhoods.
