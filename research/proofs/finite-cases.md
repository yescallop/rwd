# Exact maxima at seven and eight steps

This is an archived research argument. Complete kernel proof obligations and the current manuscript scope are tracked in [the formalization queue](../FORMALIZATION.md).


**Theorem.** For a uniform permutation of labeled nonzero zero-sum steps in the plane, with success defined as simplicity of the continuous closed polygon,
$$
p^*(7)=1/3,\qquad p^*(8)=2/7.
$$
We use two established results from the [base paper](../../paper/rwd.tex): its closed depth-two theorem (5.8) gives $p(s)\le2/(n-1)$ when some line has one or two steps strictly on one side. Its construction (4.2) attains $2/(n-1)$ for every $n\ge3$. The remaining upper bound has a finite certificate.

### Directions and label symmetries

First assume no two steps are parallel or antiparallel. Choose representatives of their supporting lines in a half-turn, list the angles in increasing order, and map them to slots $0,\ldots,n-1$ of a circle of $2n$ slots, extending to antipodes by adding $n$. An increasing piecewise-linear interpolation in angle has a lift satisfying $f(t+\pi)=f(t)+n$ in slot units. Hence shorter turns remain shorter with the same sign, and the winding of a closed sequence of such turns is unchanged. Every input now gives exactly one ray from each antipodal pair. Length-dependent determinant magnitudes are left free.

Outside the depth-two case, each open side of any line through a step contains at least three other steps. In fact noncollinearity and zero sum force both sides to be nonempty. Keep all binary choices of ray slots satisfying this necessary condition. Rotating the slots, reflecting them, and relabeling preserve the counting problem; reflection swaps left and right and negates winding. The cyclic list of successive integer gaps determines the rays up to rotation. Its reversed list accounts for reflection. The first two columns of the table below result from testing all $2^n$ sign choices. As a separate check the verifier enumerates all $n$-subsets of the $2n$ slots, rejects antipodal pairs, tests both sides, and checks that the retained subsets are exactly the disjoint dihedral orbits of the listed representatives.

For a fixed system of directions, rotating the *walk order* translates its curve, and reversing the order traverses a centrally inverted curve in reverse. Each unoriented order has $2n$ labeled representatives, regardless of repeated vector values. Fix label zero first and keep the orientation whose second label is smaller than its last. This leaves $(n-1)!/2$ orders. Slot symmetry and walk-order symmetry act on different objects.

### Necessary conditions for simplicity

By the exterior angle theorem a simple polygon has total signed exterior turn equal to one positive or negative revolution. Retain an order only if the sum of the short differences of successive ray slots, including the final-to-first difference, is $\pm2n$. Differences of $\pm n$ cannot occur under the nonparallel assumption.

For each three-element set of rays enclosing zero strictly (equivalently all three successive angular gaps are less than a half-turn), there are positive coefficients $A,B,C$ with $Aa+Bb+Cc=0$. Choose a largest coefficient, say $B$. In the consecutive ordering $a,b,c$ the first and third segments meet, since
$$
(1-A/B)a=a+b+(C/B)c
$$
with both segment parameters in $[0,1]$. They are nonadjacent for $n\ge4$, and reversal gives the other forbidden order with $b$ in the middle. The same choice applies every time this triple occurs, including across the seam of a cycle. When coefficients tie, deleting just one maximizing choice still gives a valid upper bound. Independent choices across triples include every realizable assignment.

### Finite certificate

Let $P$ be the turn-compatible unoriented orders. For triple $t$ and middle $b\in t$, form $F_{t,b}\subset P$ by inspection of the cyclic neighbors of $b$. For an assignment $b_t$ we must bound $|P\setminus\bigcup_t F_{t,b_t}|$.

| $n$ | slot representative | raw retained subsets (all orbits) | total orders | pass turning | triples | certified upper bound | needed |
|---|---|---:|---:|---:|---:|---:|---:|
| 7 | 0,2,4,6,8,10,12 | 2 | 360 | 183 | 14 | 106 | 120 |
| 8 | 0,1,3,5,7,10,12,14 | 32 | 2520 | 1272 | 20 | 700 | 720 |
| 8 | 0,1,3,6,7,10,12,13 | 32 | 2520 | 1272 | 20 | 700 | 720 |

The 32 raw subsets are shared by the two eight-step rows. The [certificate](../angular_count.py) recomputes its masks a second way using integer ray representatives and signed crossings of an angular cut. For seven steps it also intersects masks exhaustively over $3^{14}$ assignments. The value 106 is the maximum for that relaxation. At eight steps 700 is an upper bound, sufficient for the theorem.

For completeness, here is the pruning certificate used by the program. With surviving set $Q$ and some unassigned triples, put $h(q)=\#\{t\text{ remaining}: q\in\bigcup_{b\in t} F_{t,b}\}$. Charge $1/h(q)$ to $q$ for each selected middle that eliminates it in the remaining triples. An eliminated order pays at most one, and an order with $h(q)=0$ never pays. Hence a lower bound on the number of additional losses is
$$
L=\sum_{t\text{ remaining}}\min_{b\in t}\sum_{q\in Q\cap F_{t,b}}1/h(q).
$$
If $\lceil L\rceil\ge |Q|-\text{target}$ the branch is certified. Otherwise branch on all three middles, stopping at an assignment or when $|Q|\le\text{target}$. The computation scales by a common integer denominator and compares to $(|Q|-\text{target}-1)$ with a strict inequality. A second search for eight steps uses only the losses from $h(q)=1$: these sets for different triples are disjoint, so the lower bound needs no fractional charges. Both searches must succeed.

### Removing genericity

In the zero-sum parameter space the pairwise determinant polynomials are nonzero polynomials: one can prescribe two independent vectors and balance them using the remaining labels. Avoid their finitely many zero sets in any open neighborhood of a nonzero-step list. All simple orders persist in a common such neighborhood. Indeed distances between nonadjacent compact edges stay positive and adjacent nonzero edges remain free of reverse overlap. Thus the universal bound on generic lists extends to all lists. A perturbation may change the depth and may require the known depth-two theorem; this step transfers the **universal** ceiling, not the smaller table entry for a particular angular system. Combining with the matching construction finishes the proof.
