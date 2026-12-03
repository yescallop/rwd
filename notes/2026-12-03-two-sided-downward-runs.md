# Testing both downward runs at a vertical insertion

**PROVED-INFORMAL.** Let the upward steps of a closed list be $(0,h_i)$,
$1\le i\le d$, and its remaining steps $(a_j,-b_j)$, $1\le j\le m$,
with all heights and drops strictly positive. Assume $a_j\ne0$ and
$9/20\le p:=\#\{a_j>0\}/m\le11/20$. There is no restriction on the
magnitudes or the correlation of $a_j,b_j$. Write $n=m+d$. For $d\ge3$
the conjectured upper bound holds whenever
\[
  m\ge 10^{11} d^3 .
\]
For equal downward drops it suffices that $m\ge700d^3$. In particular the
bound holds for *every* choice of the three upward heights and downward
drops at exact depth three in the indicated sign-balanced, large-$m$ regime.
The numerical cutoffs come from a sampling bound below.

## A necessary local test

Place a single upward edge at abscissa zero, running from height $0$ to
$h$. Trace the preceding downward run backward from its lower endpoint
and the following downward run forward from its upper endpoint. If each
run drops at least $h$ in its forward orientation, the first downward
labels on these traces must have the **same** sign of horizontal increment
in the original forward traversal. Indeed the traces define continuous
graphs $x=f(y),g(y)$ on $[0,h]$ with $f(0)=g(h)=0$. Each graph must
avoid the upward edge at every other level, endpoints included. If the
two horizontal increments have opposite signs, the two graphs leave
their respective endpoints on the same side of zero. Then $f-g$ has
opposite signs at $0$ and $h$, so the two downward paths meet. We use
disjoint neighboring runs, so every such contact violates simplicity.

There is a second test at either end. If the first two downward steps of
that trace have opposite horizontal signs, with the second at least as
large in absolute horizontal increment as the first, the trace returns
to the vertical line. If their total drop is at most $h$, this meets the
upward edge. Reversing the preceding run changes both horizontal signs,
so the same test applies there. A return to a far endpoint is also a
forbidden contact.

Consider an auxiliary sample of $L=20000$ independent downward labels
on each side, drawn with replacement. For every $h$ the probability
of passing the necessary local tests is at most $s=4/7$. To see this
put $\eta=1/1000$ and $v=\Pr(b\ge h/2)$ for a single draw.

* If $v\ge\eta$, each side has drop at least $h$ whenever it has two
  such labels. The probability of failing to obtain two on a side is at
  most $(1-\eta)^L+L\eta(1-\eta)^{L-1}<10^{-6}$. The probability that
  the two inner horizontal signs agree is $1-2p(1-p)$. A union bound
  gives at most $1-2p(1-p)+2\cdot10^{-6}<4/7$.
* If $v<\eta$, the four innermost labels have drop below $h/2$ except
  with probability at most $4\eta$. On each side the ordered pair gives
  a horizontal return with probability at least $p(1-p)$. Indeed the
  opposite-sign probability is $2p(1-p)$, and exchanging the two labels
  puts the larger magnitude second in at least half these cases. The
  two return tests are independent before imposing any drop condition.
  Hence the bound is $(1-p(1-p))^2+4\eta\le(1-99/400)^2+.004<4/7$.

For a common drop $b$ use $L=2$. If $h\le2b$ both runs reach $h$.
If $h>2b$ both two-step return tests are available. The errors involving
$\eta$ disappear.

## Combining the tests with an extreme gap

Work first with distinct abscissas of the $m$ gaps of the downward cycle.
For the left-odd orientation its maximum gap must contain an upward
label and its minimum gap must be empty, as proved in the
[extreme-gap count](2026-12-03-extreme-gap-budget.md). Fix a candidate
label $i$ for the maximum. Conditional on any downward cycle the event
$E_i$ consisting of these two requirements (with $i$ in the maximum)
has probability $1/(n-1)$. Thus even given $E_i$ the downward cycle
has its original uniform law.

Root the downward cycle at a uniformly random downward position. Given
the cycle and $E_i$, begin with $i$ in its maximum gap and forbid the
minimum gap. Insert the other $d-1$ labels, in fixed label order, each
time choosing uniformly among the available linear insertion slots.
This gives the exact conditional law. Every final arrangement has a
unique sequence of deletions in the reverse label order, and the number
of choices at each stage is deterministic.

With $j$ upward labels already placed there are $m-1+j$ slots, including
at least one in each allowed gap. Couple the next chosen gap to a fresh
uniform gap among all $m$. The mismatch probability is at most
$j/(m-1+j)$ by matching mass $1/(m-1+j)$ on each allowed gap. The
$d-1$ auxiliary gap indices can be taken mutually independent and
independent of the downward cycle, using this coupling conditionally at
each stage. The total mismatch probability is at most $\binom d2/m$.

Exclude also any two of these indices and the designated maximum which
are within cyclic distance $2L$ of each other. The probability is at
most $(4L+1)\binom d2/m$, including pairs involving the maximum since
the independent indices are uniform even given the cycle. On the
remaining event all $d-1$ tested upward labels are isolated, each with
$L$ contiguous downward steps on each side and with disjoint windows.

For the probability of passing all the tests, drop the condition of
distance from the maximum **after** charging its failure. For any
fixed auxiliary indices with disjoint windows, the $2L(d-1)$ downward
positions are a uniform ordered sample without replacement. This follows
from the uniform random root and the independence of these indices from
the cycle. It would in general be false after conditioning on the
maximum's location. Couple to sampling with replacement by charging at
most $\binom{2L(d-1)}2/m$ for a repeated label. The independent-window
estimate gives $s^{d-1}$. Altogether, summing the candidates $i$ and
reflecting the argument for the other orientation gives the finite bound
\[
 p(s_{\rm list})\le {2d\over n-1}
 \left[(4/7)^{d-1}
   +{(4L+2)\binom d2+\binom{2L(d-1)}2\over m}\right].
 \tag{1}
\]
If the asserted regime holds then the windows fit. An impossible
disjoint-window event can simply be discarded in the union bound.

For $d\ge3$, $d(4/7)^{d-1}\le48/49$, by successive ratios. The error
in square brackets is at most $(2L^2+2L+1)d^2/m$. The stated cutoffs
make $d$ times this error at most $1/49$ in both cases. This proves
the claimed bound. Ties in gap abscissas can be removed by perturbing
the $a_j$ within their sum-zero hyperplane while keeping their signs.
All originally simple orders persist, the drops stay fixed, and the
estimates are uniform in this perturbation. The sign balance permits
$d$ disjoint enclosing triples whenever $\min(pm,(1-p)m)\ge d$, giving
exact depth $d$ in particular under the displayed cutoffs.

There is also a consequence uniform in $d$. For all sufficiently large
$n$, the exact upper bound holds throughout $3\le d\le m$ under the
same horizontal sign balance. Indeed $B\ge d\,p(1-p)m^2$ triples strictly
enclose zero. The disjoint-triple bound with $t=\lfloor n/3\rfloor
\ge n/4$ bounds simplicity by $\exp(-d/60)$, since $m\ge n/2$,
$p(1-p)\ge99/400$, and $(65/216)(99/1600)>1/60$. So $d\ge60\ln n$
suffices. For $d<60\ln n$, eventually $m\ge n/2\ge10^{11}(60\ln n)^3$,
and (1) applies. This includes arbitrary real heights and drops at the
critical square-root scale as well as all fixed $d\ge3$.
