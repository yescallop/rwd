# Research log for the randomly walked dog

Base version `5079ebc`. These are research results with written proofs and, where indicated, Python finite certificates. The upstream Lean library formalizes the cited inputs. The deductions below have not been formalized in Lean.

The [milestone index](README.md) gives the final theorem statements, proofs, and verification command. This log preserves the order of discovery. Section 5 resolves the second witness left open in Section 1. Section 6 supersedes the earlier decay estimates. The audit in Section 8 records the precise scope of the limit in Section 7. The two saved JSON data sets now live in `research/fixtures/`.

## Setup

The input consists of labeled nonzero vectors in the plane with sum zero. A uniformly random permutation gives a closed polygonal walk. Success means its restriction to the half-open time interval is injective. Use $p$ for the fraction of successes. The depth $d$ is the minimum positive number of vectors on one strict side of a line through zero, minimizing over all oriented lines. Repeated vectors retain their labels.

The paper proves the upper bound $2/(n-1)$ for depth at most two and separately exhibits a list attaining it for every $n$. Cyclic rotations and reversal preserve success, giving $(n-1)!/2$ equally weighted unoriented orders. Proposition 5.7 gives openness of each successful permutation. Thus an upper bound on a dense set of zero-sum inputs extends to every input. Indeed finitely many successes persist simultaneously in a sufficiently small neighborhood. For bounds conditional on low depth, use Lemma 6.4(2) to retain the specified coordinate signs under perturbation.

## 1. Exact finite cases at seven and eight steps

**Core idea.** Filter unoriented orders by their turning number, then eliminate orders containing a forced local crossing. The identity of the forbidden middle step for any triple is shared across *all* permutations of the input. This couples different downward-chain orders.

**Lemma 1 (angular encoding).** For pairwise nonparallel steps, there are $n$ distinct supporting lines in the projective circle. Order representatives of their angles in a half-turn and replace them by slots $0,1,\ldots,n-1$ on a circle of $2n$ slots. Each actual ray occupies one of slots $i,i+n$. This preserves cyclic order, antipodes, enclosing triples and the index of any closed sequence of directions joined by shorter arcs. For the last fact, lift the piecewise-linear increasing change of angular coordinate to the real line, extend it to commute with a half-turn, and telescope the lifted changes. Each shorter arc still has angular displacement strictly between minus and plus a half-turn. Hence the number of full turns is unchanged.

Testing all binary slot choices is exhaustive. A rotation or reflection of the circular gap list only rotates, reflects or relabels the system and can be discarded. A configuration outside the known depth-two case has at least three other rays strictly to the left of each ray (and on the other side, by the definition and zero sum). The archived program tests both sides before applying the reflection symmetry. Testing all retained systems is sufficient.

**Lemma 2 (turn filter).** In slots, take each successive signed difference in the interval $(-n,n)$, including the last-to-first turn. A simple closed polygon has total exterior angle $+2\pi$ or $-2\pi$ by the exterior angle theorem for simple polygons. Lemma 1 therefore requires a signed sum of $+2n$ or $-2n$.

**Lemma 3 (forbidden middle).** For any triple of rays enclosing the origin strictly, their actual vectors $a,b,c$ admit a positive dependence $A a+B b+C c=0$. Choose the label whose coefficient is largest as the middle label, say $b$. Consecutive steps in the order $a,b,c$ make the first and third segments meet at

$$
 (1-A/B)a = a+b+(C/B)c .
$$

Both parameters are in $[0,1]$. The same holds for $c,b,a$. For $n\ge4$ these segments are nonadjacent, so this forbids both orders, including across the cyclic seam. This is the paper's Lemma 6.2 in coefficient form. Ties allow any maximizing label. For upper bounds we allow the three labels to be chosen independently in each triple, which includes every assignment realized by vectors.

**Finite count.** Fix label zero first and keep the representative whose second label is smaller than its last. Form the list $P$ passing Lemma 2. For each triple $t$ and middle $b$, form the subset $F_{t,b}\subseteq P$ displaying this consecutive triple with middle $b$. Count the survivors of deleting one such set per triple. The following bounds hold for *every* choice.

| $n$ | ray slots in cyclic order | unoriented orders | pass turning | triples | survivors at most | conjectured ceiling |
|---|---|---:|---:|---:|---:|---:|
| 7 | 0,2,4,6,8,10,12 | 360 | 183 | 14 | 106 | 120 |
| 8 | 0,1,3,5,7,10,12,14 | 2520 | 1272 | 20 | 700 | 720 |
| 8 | 0,1,3,6,7,10,12,13 | 2520 | 1272 | 20 | 700 | 720 |

Run `python research/angular_count.py --full-seven` from the repository root. The seven-step maximum of the relaxation is independently checked over all $3^{14}$ assignments. For eight steps 700 is a certified upper bound, not a claim about the optimum of the relaxation.

**Why pruning is sound.** At a search node let $Q$ be the surviving orders. For an order $q$, let $h(q)$ count the remaining triples for which *some* middle eliminates $q$. Each assigned triple that eliminates $q$ charges $1/h(q)$ to it. Orders with zero such triples incur zero charge. Each eliminated order pays at most one in total. A lower bound on the number of further eliminations is therefore

$$
 \sum_{t\text{ remaining}}\min_{b\in t}\sum_{q\in Q\cap F_{t,b}}1/h(q).
$$

The checker uses integer numerators with a common denominator. If the ceiling of this lower bound suffices, it prunes. Otherwise it tries all three choices. Bit masks implement finite sets. The counts of visited nodes for the three rows are 5020, 35683 and 41158.

**Conclusion.** For generic directions outside depth two we obtain $p\le106/360$ at seven and $p\le700/2520$ at eight. Together with the paper's depth-two result, this proves the conjectured upper bound on the dense set of pairwise nonparallel admissible inputs. Density follows by avoiding finitely many nonzero determinant polynomials on the zero-sum parameter space since each pair can be chosen independent when $n\ge3$. Openness extends the universal bound to degenerate inputs. The known matching construction gives $p^*(7)=1/3$ and $p^*(8)=2/7$.

**Obstruction at nine.** For slots $0,1,2,4,6,8,12,14,16$, take the enclosing triples in lexicographic order of their label triples. With zero-based indices into each sorted triple, the middle choices `20101120201120101122200220` leave 5130 orders out of 20160. The conjectured ceiling is 5040. This exact witness concerns the two necessary conditions. It gives no lower bound on the number of simple walks. There is a provable incompatibility in this assignment. Write $D_{ij}=|\det(s_i,s_j)|$. In the triples $(1,4,7)$ and $(2,4,7)$ the selected middles force $D_{14}\ge D_{17}$ and $D_{27}\ge D_{24}$, respectively. The four projective lines are ordered $1,2,7,4$ within a half-turn. Taking representatives in that half-turn makes all forward determinants positive. The planar determinant identity then gives

$$
D_{17}D_{24}=D_{12}D_{74}+D_{14}D_{27}>D_{14}D_{27},
$$

contradicting the two inequalities. Thus the first assignment can be discarded for every realization. A second assignment, `20101120101120201122200220`, also leaves 5130 orders. It passes all direct tests of this specific form (two individual middle comparisons contradicting one four-line identity). Its realizability remains open here. Numerical attempts at selecting rays and lengths did not establish feasibility or infeasibility. The checker verifies both survivor counts and the respective direct comparison tests. A next constraint is to retain the full determinant relations together with the zero-sum equations, or to test longer consecutive blocks. For example, if the segments of the first and fourth steps of a four-step block meet after replacing its two inner steps by their sum, those same two segments meet in the original walk because their endpoints are unchanged.

## 2. An all-depth bound from a supporting chord

**Core idea.** Count both arcs of a supporting chord by their own cyclic shifts. Requiring the two steps at the ends of one arc to come from the small half-plane costs an adjacency probability.

**Claim.** For $n\ge3$ and depth at most $d$, with $H_j=\sum_{i=1}^j1/i$,

$$
 p(s)\le \frac{2d+2d(d-1)H_{n-2}}{n-1}.
$$

This is a written deduction from the paper's extremum-orientation obstruction (Lemma 6.4(3)). It improves the dependence in the paper's $O(d^3\log n/n)$ estimate. The known sharp theorem for $d=2$ still gives the better bound at that depth.

**Lemma 4 (existence of a chord).** Normalize the separating functional to the horizontal coordinate. Let $U$ be the $u\le d$ positive steps. Apply the general-position perturbation stated above so the others are strictly leftward, all vertex abscissas are distinct and no three vertices are collinear. These vertex properties follow from general position by taking sums of the disjoint arcs between vertices. On a simple walk, the upper and lower hulls cannot *both* have a vertex whose two incident steps are leftward, by Lemma 6.4(3). Indeed each interior vertex of such a hull uniquely extremizes some $y+cx$. The leftmost and rightmost vertices themselves have incident steps of opposite horizontal signs.

Choose a hull chain without a vertex with two leftward steps, and follow it in increasing horizontal order. At the leftmost vertex the outgoing polygon step belongs to $U$, whereas at the rightmost it does not. Consider the first chain vertex whose outgoing step does not belong to $U$. Its incoming step belongs to $U$, and its chain predecessor's outgoing step belongs to $U$. The hull edge between these vertices is the desired directed chord $P Q$. All other vertices are strictly on one side. On the *forward polygon arc* from $P$ to $Q$, both the first and the last steps belong to $U$, possibly the same step if the arc length is one.

**Lemma 5 (two rotations).** Fix a start slot and arc length $1\le k<n$ in a uniform permutation. Condition on the label sets and on the two oriented cyclic orders within the arc and its complement. Their roots are independent uniform choices among $k$ and $n-k$ slots. The chord displacement $w$ is fixed. Heights measured by $v\mapsto\det(w,v)$ have zero total increment separately on both arcs, since their sums are $w,-w$. For a specified side of the chord, each arc has at most one root putting all its intermediate vertices strictly on that side: it must start at its unique cyclic extremum. A length-one arc has exactly one root. Consequently the conditional probability is at most $1/[k(n-k)]$. For $k\ge2$, the two required $U$ steps must also be consecutive across the seam of the first cyclic order. If that cycle has no adjacent $U,U$ pair the conditional probability is zero.

**Counting.** For $k\ge2$, the expected number of directed adjacent $U,U$ pairs in the random $k$-cycle on a random $k$-subset is $k u(u-1)/[n(n-1)]$, by exchangeability at each slot. This bounds the probability of having at least one such pair, even at $k=2$. Sum Lemma 5 over $n$ start slots and both possible sides. The contribution for length $k\ge2$ is at most $2u(u-1)/[(n-1)(n-k)]$. For $k=1$ the sole arc step must belong to $U$, of probability $u/n$, giving contribution $2u/(n-1)$. Summing over lengths and using Lemma 4 proves the claim. For a limiting list take a perturbation keeping all original successes and the same number of positive steps. Collinear lists already have zero success probability.

**Consequence and gap.** Success tends uniformly to zero whenever $d=o(\sqrt{n/\log n})$. The paper's high-depth result gives vanishing for $d/\sqrt n\to\infty$. Thus these estimates leave a logarithmic-scale gap instead of the former gap between powers $1/3$ and $1/2$. They still leave the regime $d\asymp\sqrt n$ unresolved. The harmonic loss comes from short complementary arcs. The proof charges every candidate chord, even if a single walk has several. Improving this requires controlling their joint contribution or an additional obstruction.

## 3. Shift spacing and contraction experiments

**Core idea.** For a cyclic real increment list of length $m$, fix $0<k<m$ and count starts whose unique maximum among times $0,\ldots,m$ occurs at $k$. Extend partial sums to integer times by $F(t+m)=F(t)+F(m)$. A successful peak at time $q$ strictly dominates every other time in $[q-k,q+m-k]$. Success repeats after translation by $m$.

**Finding.** Two peaks with mutual forward distance at most $\min(k,m-k)$ would lie in each other's windows and each would be strictly higher. Thus cyclic gaps between successes exceed $\min(k,m-k)$, giving at most $\lfloor m/(1+\min(k,m-k))\rfloor$ starts. This holds for real increments including ties. The ternary enumeration in `explore.py` checks 63,972 (list, index) cases. The reciprocal-length loss still gives a harmonic sum on its own. The two-arc argument above uses the supporting chord to get a stronger overall bound.

**Contraction experiment.** On the exact integer seven-vector input in `fiber_results.json`, 184 of 720 oriented cycles are simple. Among these, 10, 48, 38 and 88 have respectively 4, 5, 6 and 7 adjacent merges that preserve simplicity. Thus deleting an arbitrary vertex of a successful walk can destroy simplicity. A contraction induction would have to control both the number of usable merges and the number of inverse expansions. No such induction is proved. The three-step method above avoids this obstruction at seven and eight.

## Reproduction and verification

The scripts use Python 3.10 or later and the standard library. From the root run

```sh
python -B research/angular_count.py --full-seven --disjoint-eight
python -B research/explore.py
python -B research/check_chords.py
```

The optional eight-step cross-check keeps only orders touched by exactly one remaining triple. The sets of these orders for different triples are disjoint, so the sum of their minimum losses is a valid integer pruning bound. The two angular systems both pass this separate counting rule.

The third command independently checks the saved fiber and contraction results. It enumerates the 720 oriented cycles for the fixture, checks the chord existence condition on each of its 184 successes and checks the chord count against the separate bound for every arc length. The total numbers of admissible supporting chords over all cycles, by length 1 through 6, are 720, 144, 108, 76, 80 and 94. These fixture checks exercise endpoint conventions. The proof for arbitrary inputs is in Section 2.

The unchanged upstream Lean project built successfully with the pinned toolchain and Mathlib cache. This build covers the lemmas cited from the paper. The new finite certificates run in Python, and the supporting-chord argument is a written proof.

## 4. Counting pairs at the extremum of a projected arc

**Core idea.** In Section 2 an adjacent marked pair could be anywhere in the cycle. To certify a chord it must occur precisely at a cyclic extremum. Delete the two marked increments. If many of the remaining increments are large compared with both deleted increments, a random root of the remaining walk rarely satisfies the resulting barrier condition. This observation yields a power saving in the depth.

**Notation.** All random permutations are uniform permutations of labels. Constants denoted by C are positive absolute constants and can increase from line to line. An upper barrier includes equality. This relaxation always gives an upper bound on the strict events used for the polygon.

**Lemma 6 (a random subarc has small concentration).** Let a list of m≥1 real numbers contain r≥1 numbers of absolute value at least A>0. Take a uniformly permuted list, choose a uniform start among its m cyclic vertices, and independently choose a uniform length in {0,…,m−1}. For any interval I of length at most 10A, the probability that the sum on this arc belongs to I is at most C/√r.

*Proof.* By exchangeability the arc is a uniform subset conditional on its length. First use lengths 0,…,m inclusive. This subset law is generated by taking t uniform on (0,1) and including each label independently with probability t: a particular subset of size l has probability ∫ t^l(1−t)^(m−l)dt = 1/[(m+1) binom(m,l)]. Removing the full subset costs a factor (m+1)/m ≤ 2.

At least h≥r/2 large numbers have the same sign. Conditional on t and on the other inclusions, sample the selected large numbers by taking the first B in a uniformly random order of those h labels, where B is independent with distribution Bin(h,t). Along this order the sums move in one direction by at least A per step. At most 11 possible B values can hit I. The largest binomial atom is at most C/[√(h t(1−t))]. For completeness, Fourier inversion bounds any atom by the integral average of |1−t+t exp(iθ)|^h on [−π,π]. Its square before raising to the h-th power is 1−4t(1−t)sin²(θ/2). Use 1−x≤exp(−x) and sin(|θ|/2)≥|θ|/π to bound the integral by a Gaussian integral of the claimed order. Finally ∫₀¹ [t(1−t)]^(−1/2)dt=π. This proves the lemma without any sign or independence assumption on the given list.

**Lemma 7 (one-sided barrier after deleting a pair).** Suppose the m remaining numbers sum to T with |T|≤2A. Call a root good if every prefix sum from that root is at most A. With r numbers of absolute value ≥A, the probability of a good root after uniform permutation is at most C(1+r)^(−1/4). For a lower barrier negate all the numbers.

*Proof.* In one fixed cycle use lifted heights F with F(i+m)=F(i)+T. If two roots are good, the forward arc sum S from the first root to the second is ≤A; the opposite arc has sum T−S≤A. Hence T−A≤S≤A, in particular |S|≤3A. Coincident roots give S=0 as well. If f is the fraction of good roots in that cycle, two independent roots are good with probability f². Their cyclic difference is a uniform length in {0,…,m−1}, independent of the first root. Lemma 6 gives (E f)²≤E f²≤C/√r when r≥1. Use the trivial bound one when r=0. For an empty remaining list the barrier holds and r=0.

**Lemma 8 (marked seam at a strict extremum).** In a uniformly random oriented cycle on k≥2 labels, let z_i be fixed real increments summing to zero, with u marked labels. The probability that some root is a strict cyclic maximum with both incident labels marked is at most C [u(u−1)]^(7/8)/(k−1). The same bound holds for a minimum. Here strict refers to the k cyclic vertex heights, with the final duplicate omitted.

*Proof.* A prescribed ordered pair of distinct marks is cyclically consecutive in the specified order with probability 1/(k−1). Conditional on that event, read the other k−2 labels after the pair. Their order is a uniform permutation. Write A for the larger absolute increment in the pair. If A=0 a strict extremum is impossible. Starting at the seam, the first step is the second increment of the pair. Thus a strict maximum implies that every prefix sum of the remaining list is ≤A. Its total has absolute value ≤2A.

Rank the u marked labels by nonincreasing absolute increment with arbitrary tie breaking. If i is the better rank of the two endpoints, there are at least i−1 other labels of magnitude ≥A. By Lemma 7 the conditional probability is ≤C i^(−1/4). The total over ordered marked pairs is bounded by
2C Σ_{i=1}^{u−1}(u−i)i^(−1/4) ≤ C' u^(7/4).
For u≥2 this is ≤C''[u(u−1)]^(7/8); u=0,1 has no pair. Include the adjacency probability and use the union bound.

**Theorem (uniform vanishing).** For every admissible n-step list of closed depth at most d,

$$
p(s)\le \frac{2d}{n-1}+ C\frac{d^{7/4}(1+\log n)}{n}.
$$

Consequently, uniformly over all lists,
$$
p^*(n)=O\!\left(n^{-1/8}(1+\log n)^{15/8}\right)\longrightarrow 0.
$$

*Proof.* Use the general-position reduction and the marked set of u₀≤d positive steps from Section 2. For arc length k≥2 condition first on its label set S. The chord is w=sum(S), and the heights zᵢ=det(w,sᵢ) on S have total zero. For each side, Lemma 8 bounds the probability over the first cyclic order that a qualifying extremum exists. Conditional on both cyclic orders there is at most one qualifying root on each arc, with independent uniform roots. Thus for each fixed start and side the bound from Lemma 8 is multiplied by 1/[k(n−k)]. Degenerate projected ties can only prevent a strict extremum. There are n starts, two sides, and the separate length-one term is ≤2d/(n−1).

The number U of marks in the uniform k-subset satisfies E[U(U−1)]=k(k−1)u₀(u₀−1)/[n(n−1)]. By concavity of x^(7/8), the expected contribution of length k≥2 is at most

$$
\frac{Cn}{n-k}\,[k(k-1)]^{-1/8}
 \left(\frac{d(d-1)}{n(n-1)}\right)^{7/8}.
$$

For k≤n/2, use 1/(n−k)≤2/n and sum k^(−1/4). For k>n/2, use [k(k−1)]^(−1/8)≤C n^(−1/4) and sum 1/(n−k). Together the sum of [k(k−1)]^(−1/8)/(n−k) is ≤C n^(−1/4)(1+log n). Multiplying by the prefactor proves the depth-dependent bound. The paper already covers collinear inputs, and its success-preserving perturbations give the result at closed depth as in Section 2.

For the depth split take d to be the actual minimum depth. For n≥6 and d≥30√(n log n), apply paper Theorem 6.3(3), giving p≤2/(n−1). Below that threshold substitute d≤30√(n log n) in the two terms just proved. The powers in the second term are n^(7/8−1) and (log n)^(7/8)·(1+log n). The cases n=3,4,5 satisfy the rate after enlarging the absolute constant. Taking the maximum over lists gives the displayed uniform rate.

**Remaining gap.** This proves the previously open uniform vanishing statement. The estimate is far above 2/(n−1) at intermediate depth. The two losses are visible: a second-moment bound for root pairs and an existence count over all supporting chords.


## 5. Exact geometric obstruction for the second 5,130 witness

**Core idea.** A middle comparison in an enclosing triple gives a half-plane constraint on a *sum* of two steps. Combine such constraints on a larger subset and compare the subset with its complement using zero sum. Both the magnitude comparisons and the shared direction system matter.

**Discovery.** Fixed-ray linear feasibility in the nine positive scale factors separated the role of closure from the role of the middle choices. Trials with the angular order preserved and deletion of unnecessary comparisons isolated four inequalities. The proof below holds for every choice of rays of this angular type, including ties in the four comparisons. No conclusion about real feasibility depends on tolerances or on a solver returning UNSAT.

**Proof.** Use zero-based labels and the same slots as in Section 1. Write [i,v]=det(s_i,v), and Dᵢⱼ=|[i,s_j]|. From the witness word, four required middles and consequences are

| triple | required middle | one necessary inequality |
|---|---:|---|
| (0,3,6) | 6 | D₀₃ ≥ D₀₆ |
| (2,3,6) | 6 | D₃₂ ≥ D₃₆ |
| (0,5,7) | 5 | D₇₀ ≥ D₇₅ |
| (4,7,8) | 4 | D₇₈ ≥ D₇₄ |

For an enclosing triple the coefficient of a label in its positive dependence is proportional to the absolute determinant of the other two labels. This proves each necessary inequality. Determinant signs follow by checking whether the counterclockwise slot difference lies in {1,…,8}.

Put V=s₂+s₃+s₆. The first inequality gives [0,s₃+s₆]≥0. Since [0,s₂]>0, we have [0,V]>0. The second gives [3,V]=[3,s₂+s₆]≤0. In the basis s₀,s₃ the vector s₇ equals αs₀−βs₃ with α,β>0, because [0,s₃]>0, [7,s₃]>0 and [0,s₇]<0. Hence **[7,V]>0**.

Now use the two remaining comparisons. They give [7,s₀+s₅]≥0 and [7,s₈+s₄]≥0, while [7,s₁]>0. These three sums, together with s₇, make up the complement of V. Zero sum thus gives **[7,V]<0**, a contradiction. This rules out the second assignment for actual zero-sum vectors. The witness does not call for a longer crossing test.

**General rule.** For any labeled finite zero-sum list, known weak signs of det(a,S) and det(b,S) propagate to det(c,S) whenever c lies in the positive cone of the two test vectors a,b (which may themselves be negated steps). If one sign is strict and its coefficient is positive, the conclusion is strict. For a fixed test vector, inequalities add over disjoint subsets and reverse on passage to the complement. A positive result for both a subset and its complement excludes the proposed shared-middle assignment, independently of n. This consistency rule strengthens the turn/triple relaxation. The two forbidden nine-step witnesses alone do not settle n=9.

## 6. A sharper barrier estimate using permutation cycles

**Core idea.** The positive sums of cycles of a uniform permutation describe the maximum of the permuted walk. A small upper barrier and small total force *every* cycle sum into a short interval. After exposing the cycle of one large label, the test still applies to the rest. Iterating saves a full inverse power of the number of large increments.

**Lemma 9 (finite maximum identity).** For fixed labeled real numbers, the maximum M of the prefix sums (including the empty prefix) in a uniform linear order has the distribution of the sum of the positive parts of the cycle sums of a uniform permutation in disjoint-cycle notation.

*Proof.* First perturb the numbers so different nonempty subsets have distinct means. In each cycle subtract its mean from all increments. Their sum is zero and the cyclic heights are all distinct: a tie would give a proper nonempty subarc of the same mean as the cycle. Rotate the cycle to start at its unique cyclic maximum. In the original coordinates its partial-sum graph now lies strictly below the chord between its endpoints at every intermediate time. Concatenate the rooted cycles in decreasing order of their means. Their chords form the least concave majorant of the concatenated graph: the broken line is concave and is met at each join, and any concave majorant must be above each such chord. Thus its faces recover exactly the cycles and their cyclic orders. Conversely any linear order splits at these faces and reconstructs itself by this operation. This is a bijection on labeled permutations. The maximum is attained at the join after the positive-slope faces and equals their total rise, including a possible maximum of zero. For arbitrary numbers, approximate by generic lists and pass to the limit in the two finite distributions (all maxima and positive-part sums are continuous). This is the finite Bohnenblust–Spitzer identity.

**Lemma 10 (cycle sums in a short interval).** Given any fixed real list and h specified entries of the same sign and absolute value at least A>0, the probability that all cycles of a uniform permutation have sums in [−3A,3A] is ≤C/(1+h). No bound on the total is needed.

*Proof.* Denote the event by G. For h≥2 distinguish one of the h labels. The other members of its cycle form a uniform subset conditional on their cardinality, which is uniform from 0 to m−1 for a list of length m. Indeed a given subset of l other members permits l! cyclic arrangements and (m−1−l)! permutations outside. Conditional on the chosen set the remaining permutation is uniform. As in Lemma 6, the cycle set can be sampled by taking t uniform on (0,1), then including each other label independently with probability t.

Write x=(h−1)(1−t). The number H of large marked entries left outside the exposed cycle is Bin(h−1,1−t). Conditional on t, the probability H<x/2 is ≤exp(−x/8), by the binomial Chernoff bound. Conditional on t alone, the chance that the exposed cycle sum is in [−3A,3A] is ≤min(1,C/√(t x)). Indeed condition on the other inclusions and independently order the h−1 marks. At most seven values of the included mark count can put that sum in the interval. Apply the binomial atom bound in Lemma 6.

Suppose a uniform bound Cₐ(1+h)^(−a) for G is already known. It holds at a=0. Condition on the entire exposed set. On H≥x/2 the remaining uniform permutation obeys the previous bound ≤C'ₐ(1+x)^(−a). Multiplying this deterministic bound by the probability of an admissible exposed sum, and separately allowing the event H<x/2, bounds P(G) by the integral over 0<t<1 of

$$
 e^{-x/8}+ C'_a(1+x)^{-a}\min(1,C/\sqrt{tx}).
$$

There is no independence assumption between H and the exposed sum. The first integral is O(1/h). On t≤1/2 the second is O(h^(−a−1/2)) by integrating t^(−1/2). On t≥1/2 it is at most Cₐ/h times the integral of (1+x)^(−a−1/2) from 0 to h. Starting at a=0 gives O(h^(−1/2)). Repeating at a=1/2 gives O(log(eh)/h), which implies the uniform bound for a=3/4. A third application gives O(1/h) since the integrand then has exponent −5/4. Enlarge constants to cover h=0,1,2. All three iterations apply uniformly to smaller lists, including the empty list.

**Corollary (barrier bound).** If |T|≤2A, the probability that a uniform linear order of the remaining numbers has maximum ≤A is ≤C/(1+r), with r the number of entries of absolute value ≥A. In the cycle representation of Lemma 9, positive parts then sum to at most A. The negative parts have total absolute value ≤A−T≤3A. Thus G holds. At least r/2 large entries have the same sign, so Lemma 10 applies.

**Theorem (stronger general upper bound).** With d the closed depth, for a universal C,
$$
 p(s)\le\frac{2d}{n-1}
      + C\frac{d(1+\log d)H_{n-2}}{n-1},
 \qquad
 p^*(n)=O\!\left(\frac{(1+\log n)^{5/2}}{\sqrt n}\right).
$$

*Proof.* Repeat Lemma 8 with the barrier corollary. A fixed adjacent pair with better rank i now costs ≤C/i. Summing over the pairs gives the marked-seam bound ≤Cu(1+log u)/(k−1) for u≥2, zero for u<2. Average over the arc label set, using U≤d and E[U]=kd₀/n where d₀≤d is the actual number of positive steps. After the two root factors and the n choices of start, the length-k contribution for k≥2 is ≤Cd(1+log d)/[(k−1)(n−k)], including both sides. The reciprocal factors sum to 2H_{n−2}/(n−1) by partial fractions. Add the length-one contribution. For the uniform estimate substitute d≤30√(n log n), then use the paper's high-depth theorem above that threshold. The exponent of log n is 1/2 from the threshold plus at most one from each of the two harmonic estimates.

**Limit of the single-chord argument.** Set the marked heights to u−1 copies of +1 and one copy of −(u−1), with k−u unmarked zeros (2≤u≤k). A strict cyclic maximum with two incident marks occurs exactly when the predecessor of the negative entry is marked. Its probability is (u−1)/(k−1). Even the sharpest universal bound on this isolated marked-seam event must retain at least linear dependence on u. Eliminating depth from the sharp conjectured inequality requires information about the rest of the polygon or how chords are selected.

## 7. An obstruction to turning and all bounded local tests together

**Claim.** Fix any integer b≥3. There is a sequence of admissible lists of increasing length for which a fraction bounded away from zero of all orders simultaneously have turning number ±1 and have *every cyclic window of at most b steps* simple as an open chain. Thus even the exact geometry of all windows of fixed length, used only to exclude locally self-intersecting windows and combined with the turning test, cannot imply uniform vanishing.

*Construction.* Take m copies of D=(1,0), q copies of A=(−m/(2q),1), and q copies of B=(−m/(2q),−1). These sum to zero. Put K=2q, with K/√m→c for a fixed c>0. Their depth is q for all sufficiently large m: each side with positive count contains at least one of the three directions, and the horizontal line isolates q upward steps.

Root the order at a distinguished rare label. The cyclic order of the K rare labels is uniform, independently of the weak composition of m describing the K gaps of D steps. Every composition has the same number m! of ways to fill its slots after fixing the rare order. Require exactly one gap to be zero, its two neighbors in the rare order to be of different types, and every other gap to have length at least b. The location of the zero gap is uniform conditional on the gap pattern having this form. A random directed edge of the rare cycle joins opposite types with probability q/(K−1).

*Geometric verification.* Every isolated rare step makes zero net turn in its excursion from D back to D. The consecutive pair makes one full signed turn because D,A,B surround the origin and their cyclic order is traversed once in one orientation. A window of length at most b contains either at most one rare step, or only the adjacent opposite-type pair among its rare steps. For one rare step, the horizontal parts are at distinct heights. For the pair, move its starting vertex to (0,0). Its two sloping edges join (0,0) to (−m/q,0) via a point off the axis. The horizontal pieces before and after are disjoint because their total length is ≤b<m/q for large m. The sloping pieces meet the axis only at the designated endpoints. All windows are therefore simple. For each finite list the strict non-intersections persist on a sufficiently small zero-sum perturbation, as does the turning number since consecutive directions are never opposite on these orders. The obstruction also has general-position representatives.

*Frequency.* Conditional on a specified empty gap, the other K−1 gaps have a uniform composition of m. Their probability of all being ≥b is the ratio below. Accounting for the K choices of the empty gap and the types of its neighbors, the total probability is
$$
 \frac{Kq}{m+K-1}
 \frac{\binom{m+K-2-b(K-1)}{K-2}}{\binom{m+K-2}{K-2}}
 \ \longrightarrow\ \frac{c^2}{2}e^{-bc^2}>0 .
$$
Indeed the binomial ratio is the product, for j=0,…,K−3, of 1−b(K−1)/(m+K−2−j). Each subtracted term tends uniformly to zero, their sum tends to bc², and the sum of their squares tends to zero. This is a lower bound on the fraction passing the tests, not on the success probability. The stronger upper bound in Section 6 forces the latter to vanish.

### Verification and discarded relaxations for Sections 4–7

Run `python -B research/check_uniform.py` for the standard-library checks. It compares the two complete finite distributions in Lemma 9 on all 461 multisets of size 1 through 6 over {−2,−1,0,1,2}, including ties and nonzero totals. For six test lists it independently counts every possible peak pair by enumerating full cycles and by deleting the pair and testing the remaining prefixes. It checks the sharp example at the end of Section 6. For the bounded-window construction it verifies the frequency 48/1092=4/91 at m=11, q=2, b=3 by enumeration, and computes turns and segment intersections for every qualifying cyclic word. These are tests of the identities and endpoint conventions. The estimates uniform in n follow from the proofs.

The optional `python -B research/probe_nine_closure.py` (SciPy) tests all 52 strict comparisons without closure and the four weak comparisons with closure at specified slopes. An exact nonclosed realization is obtained by setting sᵢ = εᵢ lᵢ (1,slotᵢ mod 9), with εᵢ=+1 for slots below 9 and −1 otherwise, and lengths l=(468,585,780,1260,1260,720,1100,1620,900). Here l denotes the horizontal scale of the displayed representative. The integer checker verifies all 52 strict inequalities, all pairwise angular signs, and the displacement sum (1453,2805). Thus tests involving only determinant relations valid without zero sum can never eliminate this witness. The LP with closure and the four weak comparisons was infeasible at all 21 sample slope lists. The arbitrary-slope contradiction is the cone argument of Section 5.

Exploratory propagation using one determinant comparison at a time, four-line product inequalities and the linear determinant row sums stopped producing new comparisons without reaching a contradiction. It failed to track the sign of the three-step sum V. Retaining subset sums supplies the missing inference. For the sharp all-n inequality, the obstacles proved here concern the single marked seam and the bounded-window relaxation. They leave open a counting rule that uses multiple chords or signs of complementary subset sums together.


## 8. Referee audit and milestone archive

**Uniform bound.** The [audited proof](proofs/uniform-bound.md) gives explicit constants. The pivot-cycle estimate holds for every remaining list, with no total-sum hypothesis. The barrier then uses the total-sum hypothesis and holds with numerator $4\times10^7$. Its derivation conditions on the full exposed set before applying the bound to the residual permutation. The marked-pair estimate first conditions on adjacency in an unrooted cycle. The two independent root factors apply afterwards. The resulting constants are $3.2\times10^8$ on the depth-dependent harmonic term and $2\times10^{10}$ on the uniform rate. The audit covers ties of projected magnitudes, zero increments, singleton arcs, empty residual lists, collinear walks and success-preserving zero-sum perturbations. The split at the high-depth threshold uses the original list’s minimum depth.

**Finite cases.** The [revised certificate](proofs/finite-cases.md) independently enumerates raw ray subsets and compares the full set with the disjoint orbits of the proposed representatives. It also reconstructs winding and all forbidden-order masks from integer vectors. There are two raw subsets at seven steps and 32 at eight. The seven-step relaxation has maximum 106. Both eight-step representatives have certified ceiling 700 under each of two pruning rules. Openness transports the universal ceiling to degenerate inputs even when perturbation changes the depth.

**Obstructions.** Both nine-step witnesses contradict weak determinant inequalities. For the second, the missing ingredient in a fixed-ray feasibility test is an argument for *all* slopes: the three-step subset and its complement give strict signs against the same ray. An integer realization of all 52 strict comparisons without closure explains why closure is essential. In Section 7 the explicit positive limit belongs to the selected gap subevent. This proves a positive liminf for the entire passing fraction; convergence of that entire fraction was not established. See the [proofs](proofs/obstructions.md) and the [audit of the earlier estimates and contraction example](proofs/auxiliary.md).

**Verification scope.** The research proofs are written mathematics. Exact Python enumeration supplies the seven- and eight-step certificates and checks finite instances of the general lemmas. The seeded linear programs are diagnostic. The Lean build covers the base paper’s modules. The [runner](verify.sh) performs the clean project build, source scan, and all five Python checks without modifying either fixture.

**Final run.** From the repository root, the isolated CPython 3.12 command below exited successfully. Lake rebuilt all project modules with zero warnings, the source scan passed, and the runner completed both finite certificates, both archived fixture comparisons, the pivot-cycle recurrence and seam counts, the determinant and bounded-window checks, and the numerical diagnostic.

```sh
uv run --isolated --no-project --python 3.12 --with-requirements research/requirements-verification.txt -- bash research/verify.sh
```


## 9. Integration into the paper and Lean determinant certificates

The LaTeX paper now contains all four audited proof notes, including the finite-case certificates, full uniform-bound argument, two witness refutations and bounded-window construction. Its abstract, frontier discussion and correspondence table distinguish written proofs from kernel verification.

The new module `Rwd.Certificates` proves cone sign propagation, the four-line product contradiction, and the signed and absolute-determinant versions of the second nine-step obstruction. The root library imports the module. The probability bounds and angular enumeration retain their written and Python-assisted proof status. Completing their Lean formalization remains a separate substantial task.

The final angular corollaries derive every sign inside Lean from the eighteen-slot encoding. The probability-barrier implication that a small positive-part sum and total bounded below force every summand into [-3A,3A] is also formalized. The LaTeX proof now uses the same Grassmann identity as the Lean code, followed by these angular corollaries. The remaining large formalization tasks are the angular counting reduction and checked enumeration for n=7,8, the finite permutation-cycle distribution identity and probabilistic barrier estimates, and the supporting-chord count linking them to the walk probability.

The integrated paper also replaces the earlier unarchived n=7 numerical anecdote of 114/360 at depth three. That figure conflicts with the exact 106/360 certificate. The rigorous generic certificate now supplies the bound in that discussion.

Validation for this integration passed: all project modules were rebuilt after `lake clean rwd`, followed by a successful `lake build` and all five Python checks from `research/verify.sh`. The root module required a rerun because its module comment was edited while the first build was in progress; the final source was rebuilt successfully. The build and source checks report zero warnings and no proof placeholders or custom axioms. `#print axioms` for all seven new lemmas reports only propext, Classical.choice and Quot.sound. Repeated pdflatex compilation resolves every reference with zero warnings or overfull boxes, and the changed PDF pages were visually inspected.


## 10. Kernel foundations and manuscript alignment

**Core ideas.** Strict maxima of shifted prefixes are encoded as peaks of integer heights with a fixed drift per period. Short forward blocks based at peaks are disjoint modulo the period. Shared forbidden-pattern charges are summed over patterns and then over orders, with at most one unit charged to each eliminated order.

**Verified findings.** New modules `Rwd.CyclicMaxima`, `Rwd.PermutationMaxima` and `Rwd.CountingCertificates` prove the integer-window packing bound, its sharp cyclic-root bound and permutation double count, weighted losses and survivor ceilings, inverse-multiplicity weights, and the strict integer pruning threshold. For zero-sum words, a negative root is exactly a strict maximum of the original cyclic heights. Root uniqueness, existence under distinct heights and the two-arc fraction at most 1/(kl), including singleton arcs, have kernel proofs.

The hull-edge induction in `Rwd.LowDepth` now allows adjacent marked steps. The public theorem `StepList.exists_supporting_chord_marked_ends` proves a supporting chord whose forward arc starts and ends with marked steps. The Type-B/Type-A lemma used by the old bound is recovered as a corollary. Shared prefix sums and cyclic-shift formulas live in `Rwd.CyclicMaxima`, and the old cycle lemma reuses the new root and double-counting results.

**Remaining obligations.** These foundations do not yet prove the improved treat-probability bound, uniform vanishing, the exact seven- and eight-step maxima or the bounded-window limitation. The exact missing links are recorded in [FORMALIZATION.md](FORMALIZATION.md). The manuscript now admits only kernel-checked proved statements. Pending main results, superseded estimates and numerical fixtures were removed from its formal theorem statements, and the verified cubic bound and n≥7 reduction remain. This entry supersedes the archival statements that treated written arguments or external enumerations as completed manuscript theorems.

**Structural corrections.** The manuscript has its original mathematical sections followed by the Lean correspondence section. Weighted counting and nine-step determinant consequences are integrated with the small cases in Section 5. Supporting chords and cyclic maxima belong to Section 6. The general research-advances section is removed. Alias counters preserve common numbering while giving each theorem environment its own cross-reference type. The correspondence table is a longtable. The abstract states only results covered by Lean declarations.


**Validation of the current kernel-only manuscript.** The full `lake build` succeeds after the shared-prefix refactor, without warnings. All 123 declarations named by manuscript blueprint tags pass Lean name/type checks and axiom inspection, with dependencies confined to propext, Classical.choice and Quot.sound. All 39 labeled theorem-environment cross-reference types match their actual environments, including Conjecture 4.1, Problem 2.7, definitions and lemmas. The multipage longtable fits the page width, every manuscript reference resolves, and the 27-page PDF has been rendered and visually checked. The five Python programs also pass as research diagnostics. The requested main probability and finite-case theorems remain incomplete, as explicitly detailed in FORMALIZATION.md.
