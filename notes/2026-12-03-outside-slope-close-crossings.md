# The local close count also works outside the secondary-slope interval

**PROVED-INFORMAL.** The conclusion of the
[middle-sector close count](2026-12-03-middle-sector-close-crossings.md)
holds without the assumption that $\sigma(u)$ is strictly between
the secondary slopes. Work at generic slopes, and reflect if needed
so $w=f(L)+f(U)>0$ with $L,U$ the lower and upper secondaries in
the resulting coordinates. All seven neighboring rises still have
intermediate slopes and $|f(R)|<w/4$.

In the additional case $\sigma(u)>\sigma(U)$, both secondary
increments in $f$ are positive and all local rising increments are
negative. Moreover $0<f(U)<|f(B)|<w/4$ for any local rise $B$:
its slope is below $\sigma(U)$ and its height exceeds $-U_y$.
The case $\sigma(u)<\sigma(L)$ would have $w<0$. The proof forcing
a crossing on an extended incoming or outgoing flank in each
together order used only the slopes relative to the rises and the
net drift. Thus its three-slot bound needs no change.

Consider $A,U,B,L,C$ as in that note. Slot one, after $U$, is
impossible. Forward from that slot there is no return to bottom:
$B$ outweighs $L$, and the last $U$ has at least two preceding
rises. The first edge $B$ goes to the left in $f$, ruling out left
simplicity since it starts on the central arc. At the top the final
overhang is just $U$ after $A$; the first visit to top level is on
$A$. In fact every earlier point has more remaining rise than drop:
going backward $U$ is covered by $A$, and the other secondary is
separated from $U$ in that direction by at least two rises. The
neutral displacement from this visit to the endpoint is negative
in ordinary horizontal position because $\sigma(A)<\sigma(U)$.
That visit is to the right of the endpoint, excluding right-odd
simplicity. The references to the central arc only concern its
one-sided neighborhoods at bottom or top level.

At slot two, before $L$, the last zero after traversing $L$ is on
$C$. The neutral displacement to it is positive because
$\sigma(C)>\sigma(L)$, ruling out the right-odd sense. If left-odd
and simple, this cut is supporting: there is no top overhang, since
in reverse order the last rise $B$ covers $U$ before reaching any
other secondary. On the only bottom overhang, the nonpositive-height
prefix consists of $L$ followed by at most part of $C$. Its
transverse displacement is strictly positive except at the start:
at negative height its slope is at most $\sigma(L)<\sigma(u)$,
and at its neutral return its abscissa is strictly positive.

For slot zero the earlier contact proof is unchanged: left success
forces a crossing of $A$ by $L$ when $B_y<D$, and is impossible
when $B_y\ge D$. In the crossing case slots zero through two are
the only possibilities and slot one is impossible, so the entire
image costs at most two. At slot three a right success is supporting
just as before. With origin at slot zero, the start of $A$, slot
zero, and slot one all have $f<w/4$; slot two is strictly below
slot three, which has $f=w+f(B)>3w/4$. This controls the terminal
portion outside the central arc. Reversal covers $A,L,B,U,C$.
Thus neighboring placements cost at most two except for the rare
left-after/right-before endpoint successes already counted in the
middle-sector proof.
