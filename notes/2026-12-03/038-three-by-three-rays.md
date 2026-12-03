# Exact depth three with arbitrary lengths on the third ray

**PROVED-INFORMAL.** Consider three copies of each of $A=(1,-1)$ and
$B=(-1,-1)$ and any $m\ge3$ labeled steps $C_i=(0,2h_i)$ with
$h_i>0$ and $\sum_i h_i=3$. For every $n=m+6$,
\[
                              p(s)\le 2/(n-1).
\]
The result is invariant under invertible linear changes of coordinates.
There are three disjoint strictly enclosing triples, while a linear
functional can isolate just the three $A$ labels. Thus the depth is
exactly three for every list in the theorem.

## Necessary tests on six gaps

Remove the vertical labels and root the remaining cyclic order uniformly.
Its horizontal increments are three $+1$ and three $-1$. A gap is a
switch if its two flanks have different types. Call a vertical word
empty if its mass $H=\sum h_i$ is zero, and heavy if $H>1$. Every
switch must be empty or heavy: if $0<H\le1$ then
$H A+H B=-(0,2H)$ exhibits a contact between the two nonadjacent
flanks, also when $H=1$. There are at most two heavy words.

For the orientation with odd side on the left every minimum-abscissa
gap must be empty. A vertical edge there would have its odd side in
the exterior half-plane. Every maximum gap must contain an insertion:
at a bare maximum the incoming $(1,-1)$ and outgoing $(-1,-1)$ make
a negative turn, whereas the odd sector must lie inside the west
half-plane. Locally the east sector has even ray parity. This argument
works at **each** tied maximum. The maximum is a switch, so each
maximum gap must in fact be heavy. The minimum and maximum exchange
roles for the other orientation (or reflect horizontally and interchange
the identical populations). These are all necessary conditions.

The binary core pattern is uniform among the $\binom63=20$ numbered
words. Given the numbers $e,h$ of empty and heavy gaps, the two disjoint
sets of their positions are uniform, independently of the core pattern.
Indeed the vertical gap lengths are a uniform weak composition, filled
by an independent vertical-label permutation. Write $G(e,h)$ for the
average probability of the three tests in one orientation. It increases
with $h$ at fixed $e$. The required finite table is

| $e$ | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|---:|
| $G(e,\min(2,6-e))$ | 0 | $1/50$ | $7/150$ | $9/100$ | $4/25$ | $1/10$ |

Also $G(4,1)=3/50$. To reproduce the calculation, for each of the 20
binary words compute the six heights just before the slots. Let $U,V,T$
be the sets of maximum heights, minimum heights and switches (a switch
before slot $i$ compares slots $i-1,i$ cyclically). The profile
$(|U|,|V|,|T|)$ has multiplicities $6,6,6,2$ for $(1,1,2),(2,1,4),
(1,2,4),(3,3,6)$ respectively. For a profile $(a,b,t)$, its success
probability is exactly
\[
 \frac{(h)_{\underline a}(e)_{\underline b}
 (h+e-a-b)_{\underline{t-a-b}}}{(6)_{\underline t}} .
\]
Use zero if required colors run out. This assigns heavy to all maxima,
empty to all minima, and either to the other switches.

## Finite bound for every number of vertical labels

Put $g_e=G(e,\min(2,6-e))$. The chance of $e$ empty gaps is
$\binom6e\binom{m-1}{5-e}/\binom{m+5}5$. For $m\ge4$,
\[
       5\sum_{e=0}^5 g_e\binom6e\binom{m-1}{5-e}
                   \le \binom{m+4}{4}.
\]
To check, expand right minus left in $\binom{m-4}{j}$, $j=0,\dots,4$,
by Vandermonde. Its coefficients are $1/2,59/10,67/10,27/10,2/5$.
Divide to obtain the one-orientation bound $1/(m+5)$.

At $m=3$ the table alone gives $(m+5)\Pr(\text{tests})\le36/35$.
Conditional on $e=4$, the two occupied gaps have counts one and two.
Both can be heavy only if the uniform singleton vertical label has mass
greater than one; at most two of the three have this property. Replace
$g_4$ by $(2/3)g_4+(1/3)G(4,1)$. Since $\Pr(e=4)=30/56$, the improved
normalized bound is $36/35-8(30/56)(1/3)(4/25-3/50)=31/35$.
Sum the two orientations. The proof needs no perturbation, integrality
of the vertical heights, or independence of the switch tests.

The largest-$m$ limit of this particular upper estimate in one orientation,
multiplied by $n-1$, is $3/5$. The result is a slice of the all-length
depth-three problem; arbitrary inclinations and unequal lengths of the
six specified steps remain outside the statement.
