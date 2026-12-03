# An unconditional two-thirds power up to logarithms

**PROVED-INFORMAL.** For every closed labeled planar list of length $n\ge3$,
\[
                  p(s)\le C\,n^{-2/3}(1+\log n)^5.
\]
The same bound holds for $p^*(n)$. In particular every pure power
$n^{-2/3+\eta}$, $\eta>0$, is an upper bound with a constant depending
on $\eta$. The proof uses the time order of the *entire* residual
bridge after pinning the two flanks and a captured word.

## The residual bridge retains its endpoint constraint

Use the [angular, gap and rectangle reductions](2026-12-03-sub-sqrt-n-audit.md),
Sections 1 and 2. For a fixed counterclockwise protected corner write
$u,v$ for its flanks at the exposed point $O$. Take a fixed neighboring
side and a specified captured word $W$, as well as the central empty
tag, conditional on this local arrangement and on the retained multiset.
Set $W=-\lambda u-\mu v$, $0\le\lambda,\mu\le1$, including $W=0$.
There are precisely $K=k-2$ remaining core labels and $K$ remaining
tagged words. If $W$ precedes $u$, the residual arc after $v$ consists
of $(\text{word},\text{core})$ pairs, ending immediately before $W$.
If $W$ follows $v$, start just after $W$ and take
$(\text{core},\text{word})$ pairs until reaching $u$. In either
case the two lists fill their respective slots in independent uniform
orders. The boundary after each whole block is a vertex of the original
walk, even with empty words.

Use at each true boundary ray $i$ of $I$ the normalized coordinates
$X=y_0/y_0(v-u)$, $Y=y_1/y_1(v-u)$ from the audit. The exposing
functional is, up to positive scale, a convex combination of these.
In either coordinate $u$ lies in $[-1,0]$, $v$ in $[0,1]$. The
start of the residual arc relative to $O$ is $v$ or $v+W$, of
absolute projected value at most 2. Its total vector is
$U=-(1-\lambda)u-(1-\mu)v$, of absolute projected value at most 1.
If the exposure test succeeds then the *negative* projections of all
residual prefixes are at most 2 in the exposing direction. Centering
each block by $U/K$ changes the projected partial sums by at most 1.
Hence the centered, negated residual bridge must have maximum at most
3 in that same direction. This implication does not condition the
residual permutation on being exposed.

On the half closer to $X$, apply the
[centered-bridge estimate](2026-12-03-centered-bridge-persistence.md)
in coordinates $X,(X+Y)/2$, and on the other half use $Y,(X+Y)/2$.
At the relevant endpoint rank both sign classes separately by decreasing
absolute projected value; let $r$ be the rank of the larger flank in its
class. The $r-1$ preceding labels of that class have at least half the
flank span there. Every residual label in the opposite class, of which
there are at least $t-1\gg K$, gives a difference of magnitude at
least $1/2$ in the selected endpoint coordinate, of the same sign in
the other endpoint coordinate. In the two half-interval coordinates
both differences have the same orientation and magnitude at least $1/4$.
Negating all block coordinates changes only their common orientation.
The conditional exposure cost on this half is therefore
\[
                   O\big((1+\log k)^4/r\big),                        \tag{1}
\]
using the trivial bound if $r=1$. The rank and cost can differ between
the two halves. All conditioning and thresholds precede the residual
cycle test.

## Summing over pairs

Put $t=\lceil n^{2/3}\rceil$, so $k=d+2t\asymp n^{2/3}$ at large $n$
in the low-triple, low-depth regime. Write $L_n=1+\log n$. The angular
alternative costs $O(L_n^2/k)$. On retained word multisets,
$e=O(k^2/n)$ and $D=O(L_n)$.

* If at least one outer gap is empty, specify that side and use its
  empty word as the captured neighbor. For a fixed pair the adjacency
  and two-empty cost is $e(e-1)/[k(k-1)^2]$. It does not fix the core
  label beyond that second empty gap. For each projection half,
  charge the pair to its larger flank. At most $2k$ pairs charge any
  numerical rank, since there are two sign classes. By (1) the cost
  summed over pairs and both sides is
  $O((e^2/k^3)k L_n^5)=O((k/n)^2 L_n^5)$.
* Suppose both outer gaps are nonempty. Flag the top
  $h=\lceil\sqrt k\rceil$ labels in each of the four projection
  lists, independently of all word assignments. For a specified flagged
  flank strict support costs at most $2/(n-1)$ on the original cycle.
  A non-supporting flagged flank satisfies the
  [unique-cut test](2026-12-03-unique-first-return-cut.md) on the
  original single steps after removing that one label: its adjacent
  outer step is in the tail and its negative is a strictly positive
  combination of the flanks. The cost is at most $1/(n-1)$. This
  argument is unconditional and includes the possibility that the
  flag was selected from several geometric witnesses. Summing the
  deterministic candidates costs $O(h/n)$.
* For two unflagged flanks with both outer gaps nonempty, the rectangle
  test supplies a captured nonempty neighbor. Summing the adjacency,
  central emptiness and one-sided capture costs gives $O(eD/k)$,
  since the nonempty pair weights have sum at most $(k-1)D/2$.
  Conditional on that capture, (1) gives $O(L_n^4/h)$ uniformly for
  both halves. The total is $O((k/n)L_n^5/h)$.

The two orientations have the same bounds; for an outgoing flagged
edge reverse time and negate steps before using the incoming test.
Adding the large-triple, large-depth and discarded-gap costs from
the audit gives
\[
 p(s)\le C\left[n^{-1}+L_n^2/k
          +(k/n)^2L_n^5+h/n+(k/n)L_n^5/h\right].
\]
The choices of $k$ and $h$ give the assertion. The uniform perturbation,
collinear case and bounded $n$ are covered in audit Section 1.

## Where a further gain is needed

Even with constant logarithmic factors, the present estimates contain
$1/k$, $(k/n)^2$, and $\sqrt{k}/n$. All three meet at $k=n^{2/3}$.
The first counts a chord with two angularly marked ends, the second
counts a core corner with an adjacent empty gap, and the third balances
rare large projections against nonempty captures. To establish a larger
power by this route one needs a joint constraint or smaller estimates
in these regimes. The inequality above retains the logarithmic factor
at the endpoint $2/3$.
