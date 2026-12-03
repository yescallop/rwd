# Run reversal proves the exact bound with a dominant downward step

**PROVED-INFORMAL.** Let a closed labeled list of length $n$ have
positive vertical steps, a distinguished step $u=(a,-H)$ with $a>0$,
$H>0$, and other nonvertical steps with positive drops of total $D$.
Assume $D<h_{\min}$, the smallest positive vertical step height.
The other signed widths are arbitrary. Then
\[
                           p(s)\le \frac{2}{n-1}.
\]
In fact with $k\ge2$ nonvertical labels, conditional on *any* attainable
multiset of the $k$ vertical gap heights having $e$ zeros, each sense
has probability at most $e/[k(k-1)]$. The result includes three
unequal right widths, three unequal left widths and arbitrary positive
vertical heights in the stated drop regime. Horizontal reflection handles
$a<0$. This extends the [one-empty result](2026-12-03-dominant-drop-one-empty.md).

## Recovering a slot after deleting the distinguished step

Work in the left-odd traversal sense. If the gap before $u$ is occupied,
the top of $u$ is the unique maximum in height: before that last
upward string, the path starting at the bottom has height at most
$H+D-h_{\min}<H$, and the string increases strictly. The negative
turn from upward to $u$ is impossible there by local exterior ray
parity. Thus $u$ follows a nonvertical label.

Delete $u$. The residual oriented cycle has period $-u=(-a,H)$ in its
infinite planar lift. Its nonvertical steps occur in descending runs
between upward strings. The original slot is in such a run, with $j$
steps of the run before it and $\ell-j$ after it, $1\le j\le\ell$.
Write $P_0,\ldots,P_\ell$ for the lifted vertices of this run in
forward order, $X_i$ for their horizontal coordinates. Put
$f(x,y)=Hx+ay$. Values of $f$ are well defined up to a common
constant on the cycle because $f(-u)=0$.

Trace the original residual path from $P_j$ to $P_j-u$, translating
the bottom height to zero. Its initial suffix of the run goes downward
to the first upward string. Its terminal prefix of the same run, one
period later, descends from the last upward string to the top at height
$H$. The middle portion from level zero on the first string to level
$H$ on the last string stays in the open band $0<y<H$ except at its
ends. Indeed, at vertices between the strings, at least one vertical
label has already been used and at least one remains, so their heights
belong to $[h_{\min}-D,H+D-h_{\min}]$. The first and last strings
reach the indicated levels since either one rises by more than the
entire run drops. If they are the same string, the middle portion
is the segment of that string between the levels.

The entire open middle portion lies strictly on the $f>f(P_j)$ side
of the chord $u$: equality in the band hits $u$, and the portion is
connected. For the sign, use a regular horizontal line sufficiently
close above zero. Its only crossings are $u$ downward and the first
string upward, by the band margins just proved. With the odd side on
the left the downward crossing is the left one (the west exterior is
even). At equal height $f$ increases strictly with horizontal position.
In particular every vertex in a different descending run satisfies
\[
                             f(P)>f(P_j).                 \tag{1}
\]
The heights here are in a single period from the cut. The values in
(1) are unchanged on passing to another lift.

At level $H$ the last string has abscissa $X_0-a$ and the top of $u$
has abscissa $X_j-a$. Since $j>0$, the last string passes through that
level before the top is reached. Simplicity excludes equality, so
$X_0>X_j$. The whole prefix after $P_0$ stays strictly to the left of
$X_0$. It is contained in the height range of the vertical string just
before it, since that string rises by more than $D$. Any return to its
abscissa meets that string, including an endpoint return. Nonzero
width ensures that the first incident step leaves its line immediately.
Similarly, if the suffix is nonempty, level zero on the first string
has abscissa $X_\ell>X_j$ and the entire suffix before $P_\ell$
stays strictly to the left of $X_\ell$. For the empty suffix there is
no inequality to impose.

Reverse the **order** of the first $j$ labels of this descending run
and reverse the order of its remaining $\ell-j$ labels, keeping all
vectors unchanged. Keep the rest of the residual cycle fixed. The
endpoints of the run and its cut vertex are unchanged. The abscissas
in the reordered prefix are $X_0+X_j-X_i$ in reverse index order,
and those in the reordered suffix are $X_j+X_\ell-X_i$. The strict
inequalities above say that $j$ is now the unique minimum-abscissa
vertex of the entire run, endpoints included. This is an ordinary
horizontal comparison *within* one lifted run.

Map each simple left-odd full cycle to the resulting unrooted residual
cycle. For a candidate preimage its run determines the slot uniquely
by the horizontal minimum, then reversing the two pieces recovers the
preimage. Two different runs cannot both work. Their putative cut
vertices $A,B$ are vertices of the same image. Inverting at $A$
preserves $A$ and every vertex in the run of $B$, so (1) gives
$f(B)>f(A)$. Inverting at $B$ similarly gives $f(A)>f(B)$.
This proves injectivity without a genericity assumption or a choice
of tie breaking. The source uses $(n-1)!$ equiprobable full cycles
and the target has $(n-2)!$ residual cycles. Reversing the full edge
order interchanges traversal senses and preserves simplicity. The
unconditional assertion follows.

## Retaining the entire gap-height multiset

Fix the multiset and give the $k$ gaps distinct auxiliary tags,
including the empties. Given the multiset, a uniform oriented core
cycle and uniform assignment of the tags to its gaps give the correct
law: vertical words are exchangeable independently of the core.
Subdividing an occupied upward string has no effect on simplicity.
There are $(k-1)!\,k!$ equally weighted outcomes. The gap before $u$
must be empty. Delete that particular empty tag with $u$ and apply
the injection, carrying all other tags along. Inside the reversed run
all gaps are empty. For precision, hold their tags in positional
order while permuting the step labels, using the preceding occupied
string as the anchor. Deleting $u$ and its preceding gap leaves the
gap after $u$ following its predecessor. For any specified deleted
tag the output has at most $(k-2)!(k-1)!$ possible tagged cycles.
The same geometric recovery restores $u$ and the specified empty
tag uniquely, even at the end of the run. Summing the $e$ choices
proves the conditional bound. For $e=0$ the forced empty already
excludes every cycle. The condition $D<h_{\min}$ can also be checked
just on the smallest *occupied gap height* for this conditional result.

For $k=6$ with three steps of each horizontal sign and at least three
verticals, all drops positive give exact depth three: pair the right
and left steps and add distinct verticals to obtain three disjoint
strictly enclosing triples, while a tilted horizontal functional
isolates the three right labels. No equality of widths or directions
of the descending steps is used.
