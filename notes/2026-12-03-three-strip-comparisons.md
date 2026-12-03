# Exact bound with six arbitrary transverse steps of common width

**PROVED-INFORMAL.** Suppose a closed labeled planar list has, in some
linear coordinates, three steps $(1,-a_i)$, three steps $(-1,-b_i)$,
and $m$ steps $(0,h_j)$ with $h_j>0$. The six numbers $a_i,b_i$ are
arbitrary real numbers. For $n=m+6$,
\[
                            p(s)\le {2\over n-1}.
\]
In fact, conditional on the unordered multiset of the six vertical
gap heights, either traversal sense costs at most $e/30$, where $e$
is the number of empty gaps. This sharpens the
[positive-drop theorem](2026-12-03-six-variable-drops.md) and includes
the [three-ray theorem](2026-12-03-three-by-three-rays.md).

The depth is at most three by a functional close to horizontal taking
negative values on the vertical ray. With $m\ge3$ it is exactly three
whenever $a_i+b_{\pi(i)}>0$ for some matching $\pi$ and all $i$, by
three disjoint strictly enclosing triples. For instance take
$a=(-4,3,8)$, $b=(-2,4,6)$ and $h=(4,5,6)$. The pairs with sums
$-4+6$, $3-2$ and $8+4$ certify depth three. No shear fixing the
abscissa axis coordinate can make all six drops positive in this example.

## The comparison at each extreme

Work with the odd side on the left. Root the binary core uniformly.
Its 20 sign words are equally likely. On a fixed word the right and
left labels fill their slots by independent uniform permutations.
The six tagged gap heights, conditional on their multiset, fill their
slots uniformly and independently of the core. These are the ordinary
uniform weak composition and vertical-label permutation laws. In
particular all heights are nonnegative and sum to $S=\sum(a_i+b_i)$.

At an abscissa extremum write $H$ for the gap height and $D=a+b$
for the sum of its two incident drops.

* At every global maximum, $H>D$. For $H>0$ and $0<H\le D$ the two
  sloping flanks meet a horizontal distance $H/D\le1$ from the gap.
  If $H=0$, the bare maximum has turn determinant $-D$. Simplicity
  with odd side on the left requires a positive turn at a supporting
  maximum. A zero determinant here retraces a segment.
* At every global minimum, $H=0$ and $D>J_L+J_R$, where $J_L,J_R$
  are the heights in the preceding and following core gaps. A positive
  vertical string at the minimum would have its odd side in the exterior
  west half-plane. At the bare minimum the positive-turn test gives
  $D>0$. Translate the start of the incoming left step to $(x,y)$.
  The outgoing right step ends at $(x,y-D)$. On this same vertical
  line the preceding string occupies $[y-J_L,y]$ and the following
  one occupies $[y-D,y-D+J_R]$. They must be disjoint, also when a
  string is its single endpoint. This gives the strict inequality.

The turn test at a tied extremum is local. Near the vertex the west
sector at a minimum (east at a maximum) is exterior by a ray to
infinity. The odd sector lies on the interior half-plane side, which
requires a left turn in the chosen traversal. This uses finite polygonal
ray parity. Every occupied or bare extremum above refers to an individual
visit, even if several visits have the same abscissa.

## Counting the four binary profiles

The core profiles, listed by (peaks, maxima, minima), have multiplicities
$6,6,6,2$ for $(1,1,1),(2,2,1),(2,1,2),(3,3,3)$. Here a peak is
any right-to-left switch. Representatives up to rotation, in that
order, are $+++---$, $++-+--$, $--+-++$ with the latter read starting
at its unique maximum, and $+-+-+-$. In the third representative the
heights before the six steps are $0,-1,-2,-1,-2,-1$.

On the first profile require the bottom gap empty, of probability
$e/6$. The two strict slice inequalities and the cyclic three-group
count in the [unit-strip argument](2026-12-03-six-variable-drops.md)
cost at most $1/3$ given this empty gap. Indeed each strip's demand is
the sum of its right and left drops. The three demands are exchangeable.
The right-going and left-going graphs are respectively below and above
on every interior vertical slice, regardless of their slopes. Thus the
same strict net-rise inequalities hold. Rotating group sizes $(1,2,2)$
uses only nonnegativity of the five gap heights. This profile contributes
at most $(6/20)(e/6)(1/3)=e/60$.

For each of the next two profiles first require **one designated bottom
gap** empty, at cost $e/6$. Choose it using the binary sign word only.
There are three extremal visits at alternating gaps, each pairing one
right and one left step. These pairs exhaust the six labels. Consequently
the ordered triple of their demands has the same law on both profiles,
namely sums of independently permuted right and left drops. Compare
these three demands to three distinct heights from the five remaining
slots. Their joint law is an independent uniform sample without
replacement from the same five tagged heights on both profiles.
The choices of slots below depend only on the sign word.

* With two maxima, use their own two heights for their two comparisons
  and any third remaining slot for the bottom demand. Both of the first
  two comparisons must win, meaning height strictly greater than demand.
* With two minima, use the top's own height, the other bottom's own
  height, and a middle-level gap neighboring the designated bottom.
  Compare each to its corresponding extremal demand. The top must win.
  The other bottom has zero height and positive demand. The middle gap
  at the designated bottom has height strictly less than that bottom's
  demand by the neighboring-string test. Thus the two bottom comparisons
  must both lose.

Let $W$ be the number of wins. Its conditional law is common to the two
profiles, including when some residual slots are empty. Always $W\le2$
since the three sampled heights sum to at most $S$ and the three demands
sum to $S$. By exchangeability the first profile in this comparison
costs at most $\Pr(W=2)/3$ given the designated empty. The second costs
at most $\Pr(W=1)/3$. The distinction remains valid with equality in
any individual numerical comparison. The profile multiplicities agree,
so their combined contribution is at most $(6/20)(e/6)(1/3)=e/60$.
If $e=0$, the empty-gap requirement already excludes every profile.

In the alternating profile all three maxima would win against their
disjoint demands, which sum to $S$. This is impossible. Adding the
profile costs proves the conditional $e/30$ bound. Finally each gap
has probability $5/(m+5)$ of being empty by stars and bars. Thus one
sense costs at most $1/(m+5)$. Reflection in the vertical axis gives
the same bound for the other sense. The proof allows tied gap masses,
tied abscissas, zero or negative pair demands, and arbitrary positive
sizes of the individual vertical labels.

As a finite check with signed drops, use the displayed $a,b$ and six
tagged slots with the first $e$ heights zero. In the slots $j=e,\ldots,4$
(numbered from zero) set $H_j=1+((j+e)\bmod 3)$, and give slot 5 the
rest of the total 15. For $e=0,\ldots,5$, closed-segment enumeration
over $5!$ oriented core cycles and $6!$ height assignments gives
$0,1190,2216,2898,4440,6240$ left-odd simple orders, respectively, out
of 86400 each. It also verifies both extremal gap inequalities on every
accepted order. Here nonadjacent endpoint contacts and adjacent
backtracking are failures. The argument above establishes the bound for
arbitrary real input.
