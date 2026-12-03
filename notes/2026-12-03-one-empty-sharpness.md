# Sharpness with one empty gap at exact depth three

**PROVED-INFORMAL.** For each $m\ge5$ there is an exact-depth-three
list in the [common-width theorem](2026-12-03-three-strip-comparisons.md)
attaining its conditional bound $1/30$ per traversal sense given exactly
one empty gap. In fact this works for every attainable multiset of gap
heights with one zero in the construction. Consequently the unconditional
constant two is asymptotically sharp even in this depth-three family.

Here is a construction for any $q\ge2$ and $m\ge2q-1$. Start with $m$
vertical unit steps, $q$ horizontal left steps, $q-1$ horizontal right
steps, and a distinguished right step $(1,-m)$. The horizontal steps
have width one. Condition on a core sign word with a unique minimum,
its minimum gap being the only empty one, and the distinguished step
being the right step leaving that minimum. These conditions guarantee
simplicity. In the strip between the minimum and the next integer
abscissa the distinguished diagonal and the horizontal arrival at the
minimum meet at their common endpoint only. The rest of the boundary
has abscissa at least the right boundary of this strip. From the end
of the diagonal to the start of the horizontal arrival it rises
monotonically, with a nonempty upward string in each intervening gap,
including the first and last. Its horizontal edges lie at distinct
intermediate heights. It is embedded and meets the two strip edges
only at their joins. The sense is left-odd since the bare minimum turns
left. Reflecting the geometry or reversing the list order gives the
opposite-sense count (reversing an edge order reflects the traced path
through the origin and reverses traversal).

Now give each of the $2q-1$ horizontal steps a small positive downward
drop and subtract the sum of those drops from the distinguished drop.
Keep all widths and all vertical steps fixed. For fixed $q,m$ all the
orders just counted persist by openness and finiteness. The drops can
all be made positive. A matching of right steps to left steps and to
distinct vertical labels gives $q$ disjoint strictly enclosing triples,
and a tilted horizontal functional isolates the right steps. The depth
of the resulting list is exactly $q$.

A uniform balanced binary core of length $2q$ has a unique minimum
with probability $q/(2q-1)$. Indeed, at a prescribed root a strictly
positive excursion has one initial right and one final left step and
a nonnegative excursion of length $2q-2$ between them. The inner count
is $\binom{2q-2}{q-1}-\binom{2q-2}{q}$ by reflecting a prefix ending
at its first visit to $-1$. Multiply by $2q$ roots and divide by
$\binom{2q}{q}$. Independently, the outgoing right label there is the
distinguished one with probability $1/q$, and the unique empty gap
is there with probability $1/(2q)$. These factors give a conditional
lower bound $1/[2q(2q-1)]$ per sense. At $q=3$ the upper bound from
the common-width theorem matches it exactly. For an integer check take
$q=3$, five vertical steps of height 20, distinguished drop 95 and the
five other drops one. Assigning five heights 20 and one zero to the six
gaps gives precisely 2880 left-odd simple outcomes among $5!\,6!=86400$
tagged outcomes by the closed-segment test.

More explicitly, put $k=2q$ and $n=m+k$. The one-empty contribution
alone gives
\[
  p(s)\ \ge\ {2\over k(k-1)}
      {k\binom{m-1}{k-2}\over\binom{n-1}{k-1}}
   ={2\over n-1}
      {\binom{m-1}{k-2}\over\binom{n-2}{k-2}} .
\]
The last ratio is the probability that after forbidding one designated
gap all other gaps are occupied. It is at least
$1-(k-1)(k-2)/(n-2)$ by a union bound for another empty gap. Thus the
lower bound is $(2-o(1))/(n-1)$ also for growing $q=o(\sqrt n)$.
The exact upper bound used here is specific to $q=3$ (and the known
depth-two result at $q=2$).
