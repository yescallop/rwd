Status: REVIEW (OpenAI GPT-6.2 Sol). The counting identities and finite witnesses below are checked. The proposed proof routes are open.

# Merge induction and the three-run balance

Write $T(s)=(n-1)p(s)$ for a closed list of $n$ labeled steps. If $C(s)$ is the count of simple oriented cyclic orders, then $T(s)=C(s)/(n-2)!$. The exact conjecture asks for $T(s)\le2$. The [intermediate-conjecture report](006-intermediate-conjectures.md) gives two ways to make induction precise. P1 asks for a merge of angular neighbors with $T(s/\{i,j\})\ge T(s)$. P2 asks for an improving or neutral merge within a minimum-depth marking, which also reduces depth. Either comparison would suffice in its stated scope. The unrestricted best-pair comparison from our discussion has a weaker conclusion than P1.

## What a merge comparison has to count

Let $e=\{i,j\}$ be a pair whose sum is nonzero. Any contracted cyclic order has two inverse expansions, one for each order of the pair. Let $L_e$ count nonsimple inverse expansions of *simple* contracted orders. Let $B_e$ count simple orders with the pair adjacent whose contraction is nonsimple. Counting the simple orders that survive in both directions gives
\[
p(s/e)=
\Pr_s(\text{simple}\mid e\text{ adjacent})
+\frac{L_e-B_e}{2(n-2)!}.
\]
The two terms expose separate obligations. The first asks which adjacencies are common among simple cycles. The second accounts for crossings gained or lost when the adjacent edges are shortened to their chord. For a same-ray pair both counts vanish, leaving the exact adjacency identity in the report. Its G5 witness rules out requiring both favorable adjacency and a nonnegative correction on the same angular pair in general.

Uniform averaging over pairs already loses on the standard maximizing list. Its two exceptional vectors are independent and the remaining vectors are positive multiples of their negative sum. Simplicity is equivalent to adjacent exceptional labels. Indeed, after changing coordinates so the exceptional vectors are $(-1,0)$ and $(0,-1)$, separated exceptional labels leave a nontrivial diagonal run between them, and the second exceptional edge crosses the first. When the exceptional labels are adjacent, the walk is a triangle with one subdivided side. Merging the exceptional pair makes the list collinear. Every other merge retains the two-exceptional form and has normalized count $2$. Hence for $n\ge4$ the uniform mean of $T(s/e)$ is $2(1-1/\binom n2)$.

## What counting ears gives

A strict ear has three consecutive vertices whose joining diagonal, apart from its endpoints, is inside the polygon. Removing it keeps the contracted walk simple. Given an oriented contracted polygon and the pair of labels, at most one expansion restores a strict ear. The ear tip must be on the exterior side of the contracted edge, while the two possible tips lie on opposite sides. This uses only strict ears, where the two flank directions are nonparallel. See [Meisters, *Polygons Have Ears*](https://digitalcommons.unl.edu/mathfacpub/54/).

For a fixed pair $e$, let $q_e$ be the probability that it forms a strict ear conditional on simplicity. If $p(s)>0$, double counting gives
\[
T(s)q_e \le p(s/e).
\]
The count on the left before dividing by $(n-2)!$ is $C(s)q_e$, and the contracted simple cyclic orders number $(n-2)!p(s/e)$. Summing over pairs gives $T(s)\mathbb E[\#\text{strict ears}\mid\text{simple}]\le\sum_e p(s/e)$. Pairs summing to zero contribute zero and can be omitted. Thus $q_e\ge1/(n-2)$ for some pair would imply an improving or neutral merge. In a minimal-length counterexample to the main conjecture, every $q_e$ would have to be strictly smaller than $1/(n-2)$ by the bound at length $n-1$.

**Finite obstruction to the universal ear-frequency criterion.** Take three copies of each of $(1,0),(0,1),(-1,-1)$. Fix the first label on the first ray. Of the $560$ ray words, $24$ are simple, with six having three strict ears and eighteen having four. All $27$ cross-ray label pairs are equivalent by symmetry, so each has $q_e=90/(24\cdot27)=5/36<1/7$. Same-ray pairs have $q_e=0$. Yet the original $T$ is $12/35$, a same-ray merge gives $3/5$, and every cross-ray merge gives $1/3$. In this list, the improving merges are exactly the ones a strict-ear argument cannot see. This witness uses tied directions and tests a sufficient criterion for the merge conjecture.

## A weaker target than bounding every three-run class

Consider three labeled steps on one ray $A$ and $m$ steps on the other two rays together. Write $q_r$ for the conditional simplicity probability given $r$ maximal runs of $A$, and put $b_r=2(m-r)/(m(m-1))$. The $A$-run lengths are a uniform weak composition of three into the $m$ gaps of the residual cycle. Consequently, for $m\ge3$,
\[
w_r=\Pr(r\text{ runs})=\frac{\binom mr\binom{2}{r-1}}{\binom{m+2}{3}},
\qquad
p(s)=\sum_{r=1}^3 w_r q_r,
\qquad
\sum_{r=1}^3 w_r b_r=\frac2{m+2}.
\]
The last equality follows either by direct summation or from $\mathbb E[r]=3m/(m+2)$. The report proves $q_1=b_1$ for generic transverse weights and $q_2\le b_2$ by applying the separated two-run bound to each possible pair sum. Upper bounds proved for generic weights transfer to ties by openness within the fixed rays. For generic weights the exact depth-three target on this slice is equivalent to
\[
\boxed{(m-2)(q_3-b_3)\le6(b_2-q_2).}
\]
This retains the deficit from the two-run class. It permits a three-run surplus whenever the two-run class has saved enough. The separated-run target $q_3\le b_3$ would suffice on its own. The average minimum-ray merge criterion is stronger here. It asks for $\mathbb E[3-r\mid\text{simple}]\ge6/(m+1)$, which becomes
$q_3\le b_3-\frac{m-5}{m-2}(b_2-q_2)$ when $q_1=b_1$ and $p(s)>0$.

The report's G8 witness gives a test for any proof of the boxed inequality. At $m=6$ one fixed order of $B\cup C$ has $(q_1,q_2,q_3)=(1/3,4/15,1/4)$. Its two-run deficit is zero and its three-run surplus is $1/20$. After pooling all residual orders the probabilities are $(1/3,89/675,23/300)$. Thus even compensation between run classes needs to operate across residual orders. The [exact checks](../scripts/intermediate-conjectures/check_merge_observations.py) reproduce the ear histogram and both sets of run counts using the report's C library.

## Research priorities

1. **Attack the compensated three-run count first.** It is equivalent to the exact upper bound on the depth-three three-ray slice and already incorporates the proved two-run estimate. Look for swaps of the $B,C$ runs that transport surplus across residual cycles, with the two-run counts kept in the comparison. Use G8 to reject arguments that fix one residual cycle throughout.
2. **Stress-test general merge induction separately.** For a proposed pair test, track the adjacency probability and the signed correction $L_e-B_e$. On the known multiscale, strip-collapse, and high-simple-count witnesses, determine which pairs preserve $T$ and why. The three-ray ear witness makes near-parallel and same-ray pairs an essential test. A successful transfer beyond exact rays needs a count of the crossings created by replacing two edges with their chord.
3. **Keep the two-thirds assembly as the all-length formalization milestone.** The centered-bridge theorem is already verified. The remaining boundary-ray and conditional sampling steps there are an identifiable Lean target. The exact-count track should use further short-rise and three-ray subfamilies to test mechanisms that can survive changes of scale and direction.
