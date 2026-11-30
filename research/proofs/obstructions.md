# Two nine-step certificates and a limit on local crossing tests

This is an archived research argument. Complete kernel proof obligations and the current manuscript scope are tracked in [the formalization queue](../FORMALIZATION.md).


## Two infeasible assignments of forbidden middles

Use the [angular counting convention](finite-cases.md). The ray slots are
$(0,1,2,4,6,8,12,14,16)$ on an eighteen-slot circle. Label them in this order from zero. Enumerate the origin-enclosing triples in lexicographic order and encode each middle by its zero-based index within the sorted triple. Each of the following words leaves 5,130 unoriented orders after the turning and triple filters. The proposed nine-step ceiling is 5,040 out of 20,160. The counts concern a relaxation. Neither word describes a zero-sum configuration.

Write $D_{ij}=|\det(s_i,s_j)|$. In an enclosing triple the positive dependence has coefficients proportional to the absolute determinants of the opposite pairs, by the planar three-vector identity. Thus the chosen middle forces its opposite determinant to be maximal, allowing equality.

**First word,** `20101120201120101122200220`. The choices in $(1,4,7)$ and $(2,4,7)$ force $D_{14}\ge D_{17}$ and $D_{27}\ge D_{24}$. The supporting lines occur in the projective order $1,2,7,4$. Take same-half-turn representatives in this order so all forward determinants are positive. The four-vector determinant identity gives
$$
D_{17}D_{24}=D_{12}D_{74}+D_{14}D_{27}>D_{14}D_{27},
$$
contradicting the two comparisons. Replacing a representative by its opposite did not affect absolute determinants.

**Second word,** `20101120101120201122200220`. Let $[i,v]=\det(s_i,v)$. Four choices suffice.

| Triple | Middle | Required comparison |
|---|---:|---|
| $(0,3,6)$ | 6 | $D_{03}\ge D_{06}$ |
| $(2,3,6)$ | 6 | $D_{32}\ge D_{36}$ |
| $(0,5,7)$ | 5 | $D_{70}\ge D_{75}$ |
| $(4,7,8)$ | 4 | $D_{78}\ge D_{74}$ |

Set $V=s_2+s_3+s_6$. The slot differences determine all signs: $[i,s_j]>0$ precisely for positive counterclockwise differences less than nine. The first comparison gives $[0,s_3+s_6]\ge0$, hence $[0,V]>0$ because $[0,s_2]>0$. The second gives $[3,V]=[3,s_2+s_6]\le0$. Also $s_7=\alpha s_0-\beta s_3$, where
$$
\alpha=[7,s_3]/[0,s_3]>0,\qquad \beta=-[0,s_7]/[0,s_3]>0.
$$
Therefore $[7,V]>0$. But the other two comparisons give $[7,s_0+s_5]\ge0$ and $[7,s_8+s_4]\ge0$. Adding $[7,s_1]>0$ and $[7,s_7]=0$ makes the determinant against the complement of $V$ strictly positive too. The zero-sum equation makes this impossible. This argument includes ties, without any margin assumption from optimization.

Closure matters: write $j_i$ for slot $i$, put $x_i=\ell_i$ if $j_i<9$ and $x_i=-\ell_i$ otherwise, and take $s_i=(x_i,x_i(j_i\bmod9))$, where
$$
\ell=(468,585,780,1260,1260,720,1100,1620,900).
$$
All 52 comparisons in the second word are strict and all required angular signs hold, but the sum is $(1453,2805)$. The [integer checker](../check_uniform.py) verifies each input to these statements. A fixed-slope linear program helped find the comparisons and is unnecessary for the contradictions. No full nine-step bound follows.

## Bounded windows and total turning

**Proposition.** For any fixed integer $b\ge3$, there is a sequence of admissible lists for which the fraction of orders with turning number $\pm1$ and every cyclic window of at most $b$ steps simple as an open chain has positive **liminf**.

Take $m$ copies of $D=(1,0)$ and $q$ copies each of $A=(-m/(2q),1)$ and $B=(-m/(2q),-1)$. These sum to zero. Set $K=2q$ and let $K/\sqrt m\to c>0$. The horizontal line isolates $q$ steps and any nonempty strict side contains a whole directional group, so the depth is $q$ once $m\ge q$.

Root an order at a distinguished rare label. The cyclic order of the $K$ rare labels and the weak composition of $m$ into the $K$ ensuing gaps are independent and uniform: each combination has $m!$ fillings of the labeled $D$ slots. Select the subevent of exactly one empty gap, with opposite rare types at its ends, and every other gap at least $b$. An isolated rare step makes zero net turn from $D$ back to $D$. The pair makes one signed full turn since $D,A,B$ strictly enclose the origin. A window contains at most one rare step, or the adjacent opposite-type pair and no other rare step. With one rare step the horizontal parts are at different heights. With the pair their supporting intervals lie before $(0,0)$ and after $(-m/q,0)$, respectively, after translating the start of the pair to zero. Their total length is at most $b<m/q$ eventually. They are disjoint; the two sloping edges meet the horizontal axis only at the designated endpoints. All-horizontal windows are straight. These open-window conditions persist under sufficiently small perturbations for each fixed list, by separation of nonadjacent segments and absence of adjacent backtracking. Turning also persists, since no consecutive directions on these orders are opposite. Finitely many orders and windows permit a single zero-sum general-position perturbation.

The probability of a specified empty gap is $(K-1)/(m+K-1)$ by stars and bars. Conditional on this, the remaining composition is uniform. Subtract $b$ from each of its $K-1$ parts to count the allowed fillings. The empty gap is unique, and a uniform edge of the rare-label cycle joins opposite types with probability $q/(K-1)$. The resulting subevent has probability
$$
\frac{Kq}{m+K-1}
\frac{\binom{m+K-2-b(K-1)}{K-2}}{\binom{m+K-2}{K-2}}
\longrightarrow \frac{c^2}{2}e^{-bc^2}.
$$
In the product for the ratio, the $K-2$ factors have the form $1-b(K-1)/(m+K-2-j)$, $0\le j\le K-3$. The subtracted terms tend uniformly to zero, their sum to $bc^2$ and their squared sum to zero. The limit follows by taking logarithms. It is the limit of this specific subevent. Consequently the two necessary tests alone cannot imply even uniform vanishing, whereas the [global bound](uniform-bound.md) proves vanishing for the true success probability.
