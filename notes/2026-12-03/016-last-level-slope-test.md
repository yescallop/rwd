# A last-level test rules out cuts in a common outer slope sector

**PROVED-INFORMAL.** Let $m\ge6$ rises each exceed the larger of two
secondary drops, and let $u$ be the other descent. Set
$s_-=\min_{v=u,t_1,t_2}\sigma(v)$ and
$s_+=\max_{v=u,t_1,t_2}\sigma(v)$, where $\sigma(v)=v_x/v_y$.
Consider an insertion slot for $u$ in the residual cycle.

* For left-odd simplicity the last two rising labels before the slot
  cannot both have slopes above $s_+$. The first two rising labels
  after it cannot both have slopes below $s_-$.
* For right-odd simplicity reflect the two slope conditions. Thus
  if the nearest two rises on either side all lie above $s_+$,
  or all below $s_-$, neither sense is possible.

Start the residual path at the bottom of $u$ with height zero, ending
at its top at height $H=-u_y$. Let $D$ be the total secondary drop.
We have $H>D$ since $m\ge6$ and each rise exceeds $D/2$. The first
hit of $H$ cannot precede a subsequent visit to zero: that descent
would require at least $H$ total drop. The open arc between the last
zero and the first $H$ lies strictly in the band. It is strictly to
the right of $u$ for a simple left-odd insertion. Indeed choose a
regular height in $(0,H)$ outside the two secondary height intervals,
whose combined length is at most $D<H$. The residual has exactly one
crossing there, upward. On the horizontal line that crossing must be
right of $u$ by ray parity. The arc stays on that side by connectivity.

Suppose the first visit to $H$ occurs before the endpoint. The
horizontal displacement from that visit to the endpoint must be
strictly negative, by the preceding side test and simplicity at
level $H$. This height-neutral subpath contains positive amounts of
both rising and descending steps. Its rises are confined to at most
the last two rising labels: even allowing an initial partial rise,
two *complete* rises would already outweigh all the secondary drops.
If these two rises have slopes above $s_+$, the weighted mean slope
of the positive parts exceeds that of the negatives. The horizontal
displacement is therefore strictly positive, a contradiction.

If the first hit of $H$ is the endpoint, the preceding step is a rise
and approaches the top on the right of $u$. In the coordinates
$f=H(x-\sigma(u)y)$ this gives a negative $f$ increment on that rise,
so its slope is below $\sigma(u)$. This also excludes two high slopes.
A bottom version follows directly: the displacement from the start
to a later last zero must be positive, whereas two low rising slopes
make any such neutral displacement negative. If the last zero is
the start, the first step rises on the right and its slope exceeds
that of $u$. Reflection gives the right-odd tests. The arguments
are strict where used and allow equality at the untreated thresholds.
