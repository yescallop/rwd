# Persistence for an exchangeable centered planar bridge

The [Lean formalization](../2026-12-04/001-centered-bridge-formalization.md) supersedes this draft of the estimate.

Fix $K$ labeled planar vectors $c_i$, and $K$ arbitrary
labeled planar vectors $w_i$. Assign each list independently in uniform
order to $K$ slots, and form the increments $c+w$ minus their common
empirical mean $\bar v=(\sum c_i+\sum w_i)/K$. Let $S_j$ be their
prefixes. For $f_\theta(x,y)=\theta x+(1-\theta)y$, assume there are
disjoint core label sets $G,D$ of sizes $g\ge1$ and $d_0\ge c_0 K$,
respectively, and a common orientation in which both coordinates of
$c_i-c_j$ are at least $\gamma>0$ for $i\in G,j\in D$. For fixed
$B_0,c_0,\gamma>0$,
\[
 \Pr\{\exists\theta\in[0,1]:\ \max_{0\le j\le K} f_\theta(S_j)\le B_0\}
       \le C(B_0,c_0,\gamma)\frac{(1+\log K)^4}{g}.                  \tag{1}
\]
All vectors and word magnitudes are unrestricted apart from the specified
separation. The common orientation may be reversed. Centering is essential
to the argument.

## Turning a one-sided condition into absolute cycle constraints

Condition on the bijection between core and word labels. The resulting
centered blocks are uniformly ordered, so the finite minimax cycle
identity from Section 4 of the [audit](037-sub-sqrt-n-audit.md)
applies. If the sum of positive projected cycle totals is at most
$B_0$ for some parameter, the sum of negative parts in absolute value
is also at most $B_0$, since the total vector is exactly zero. In
particular every cycle $C$ then satisfies
\[
                     |f_\theta(V_C)|\le B_0 .                        \tag{2}
\]
For this upper bound we can sample an independent uniform permutation
in cycles on $K$ numbered slots and assign core and word labels to slots
by independent uniform bijections. This is precisely the averaged law
of the cycles of the paired blocks: conjugate a uniform permutation
by the slot assignment, which preserves its uniform law conditional on
both assignments. Freeze the word assignment at this stage. All
subsequent random orientations concern core labels alone.

Put $l=\log K$ and work for sufficiently large $K$. Choose
\[
       a=\lceil K l^2/g\rceil,\qquad b=\lfloor K/(200l)\rfloor .
\]
If $a>b$, then $g=O(l^3)$ and (1) follows from the bound one. Test all
cycles with lengths in $[a,b]$ and write $N$ for their number, $T$ for
their total length. Counting disjoint chosen cycles by multiplicities
gives
\[
 \mathbb E e^{T/b}\le
 \exp\left(\sum_{j=a}^b(e^{j/b}-1)/j\right)\le\exp(e).
\]
Indeed the expansion assigns nonnegative weight $e^{j/b}-1$ to each
chosen $j$-cycle, and dropping the length restriction only increases the
sum. Thus $T>K/2$ costs $O(K^{-90})$.

## Independent swaps against unused slots

Given the cycle permutation with $T\le K/2$, pair every tested slot
with a distinct untested slot by any deterministic rule. For a tested
cycle of length $s$ let $Z$ count its slot pairs containing one $G$ and
one $D$. Its mean is $\mu=2s g d_0/[K(K-1)]\ge2c_0 l^2$.
Uniformly in the partition,
$\Pr(Z<\mu/4)\le e^{-c\mu}$. To verify, force a uniformly chosen
one of the $s$ pairs to be good by choosing a uniform ordered pair of
labels of the two types in either orientation and swapping them into
its slots in succession. This gives the size-biased law $Z^*$ and
$Z^*\le Z+4$ since at most four slots move. Thus
$\mathbb E e^{-tZ}\le\exp[-\mu(1-e^{-4t})/4]$. Markov at $t=1/4$
gives the stated tail. A union bound over at most $K$ cycles loses
$O(K^{-10})$ for sufficiently large $K$.

Reveal only the unordered contents of the slot pairs and the labels
in unused singleton slots. Their orientations are independent fair
coins, also after the preceding good-count test. Freeze the orientations
of all nongood pairs. For a fixed $\theta$, flipping a good pair in the
increasing direction changes its tested cycle sum by at least $\gamma$.
A maximal Boolean chain of its $Z$ good orientations meets the band
$[-B_0,B_0]$ in at most $1+\lfloor 2B_0/\gamma\rfloor$ sets.
Averaging a uniform maximal chain counts each size-$i$ set with
probability $1/\binom Zi$. Hence the fixed-parameter probability of
(2) is at most $C\binom{Z}{\lfloor Z/2\rfloor}/2^Z\le C'/l=:q$.
The estimate holds for every offset, including the frozen words and the
centering term. Every coin affects only one tested cycle because its
partner lies outside the tested slots. The tested cycles' random vectors
are consequently independent under this conditioning.

Each constraint (2) defines a closed interval of parameters, possibly
empty. The leftmost feasible point is zero or a root of the linear
expression equal to $B_0$ or $-B_0$ for one cycle having nonzero slope.
Condition on that cycle alone and use the independent bounds for all
others. The conditional cost is at most
$q^N+2Nq^{N-1}\le C q^{-1}(2q)^N$ for large $K$, including $N=0$.
This controls a direction selected after observing the entire bridge.

## Counting the tested cycles without a loss in the power

Write $\lambda=\sum_{j=a}^b1/j$. For any $i$ with $ib\le K$,
\[
                   \mathbb E\binom Ni=\lambda^i/i! .
\]
All joint cycle profiles of $i$ chosen cycles fit, so the equality
follows by counting ordered disjoint cycles and dividing by $i!$.
Take the smallest even $m\ge20l$. Then $mb\le K$. For $u=1-2q\in[0,1]$
the even Taylor truncation of $(1-u)^N$ bounds it above (or thin the
cycles independently and apply Bonferroni). Taking expectations gives
\[
  \mathbb E(2q)^N
  \le\sum_{i=0}^m(-u\lambda)^i/i!
  \le e^{-u\lambda}+(u\lambda)^{m+1}/(m+1)! .
\]
Since $\lambda\le1+l$, the remainder is $O(K^{-10})$, using
$j!\ge(j/e)^j$. Moreover $2q\lambda=O(1)$ and
$\lambda\ge\log((b+1)/a)$, so $e^{-u\lambda}=O(a/(b+1))$.
Multiplying by $O(l)$ and adding the discarded costs bounds (1) by
$O(l^4/g)$, since $a/(b+1)=O(l^3/g)$. The constants cover bounded
$K$. The proof uses only finite permutation counting and elementary
polygon-independent probability.
