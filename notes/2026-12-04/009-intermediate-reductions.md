# Signed merge counts and conical absorption

Status: REVIEW (Gemini 4 Neon handoff from 48f9045, independently checked and
corrected). The counting identities and implications below are PROVED-INFORMAL.
The conjectured lower bounds and monotonicity comparisons remain open.

## Two signed counts for a fixed merge

Write $C(s)$ for the number of simple oriented cyclic orders of a labeled list
and $T(s)=C(s)/(n-2)!=(n-1)p(s)$. Fix $n\ge4$ and a nonparallel pair $e$.
For a simple order $P$ with consecutive steps $s_a,s_b$ from $e$, suppose the
contracted order $P'=P/e$ is simple. Put $\Delta=\det(s_a,s_b)$ and let $A$
denote signed area. The shoelace identity gives $2A(P)=2A(P')+\Delta$.
Classify the contraction by the sign of $\Delta A(P')$. Write $q_e^+$ and
$q_e^-$ for the probabilities of the two classes conditional on simplicity of
$P$, assuming $p(s)>0$.

The positive class is a strict ear. In that class the triangle with sides
$s_a,s_b$ and their chord lies on the exterior side of the directed chord
in $P'$. The interior side of a simple polygon at a directed edge is given
by its orientation, hence by the sign of its signed area. Apart from their endpoints, the two remaining
triangle sides avoid the residual arc because $P$ is simple. Attaching the
triangle to $P'$ along the chord puts the open chord inside $P$. Conversely,
cutting a strict ear off $P$ leaves a simple polygon with the triangle on
the exterior side of the chord. The negative class includes reflex removals
and orientation-reversing contractions. For example, the order
$((2,-4),(2,4),(-1,-1),(-3,1))$ is simple and has signed double area $12$.
Contracting the first two steps yields a triangle of signed double area $-4$.
The count uses the sign test directly.

Each simple $P'$ has two labeled inverse expansions, with opposite
determinants and the same nonzero $A(P')$. Each sign occurs at most once
among its simple expansions. Thus
\[
C(s)q_e^+\le C(s/e),\qquad C(s)q_e^-\le C(s/e),\qquad
C(s)(q_e^++q_e^-)=2C(s/e)-L_e,
\]
where $L_e$ counts nonsimple expansions of simple contracted orders.
In particular, $T(s)(n-2)q_e^\pm\le T(s/e)$ for each sign separately.

## Implications for ear-frequency targets

- **Sufficient, open.** If every general-position list of length $n\ge4$
  with $p(s)>0$ has an angularly adjacent pair with
  $q_e^+\ge 1/(n-2)$, then the normalized count does not decrease under that
  merge. Induction on length proves the exact bound. At each length,
  lower semicontinuity extends the estimate from general position to all
  lists. This allows the inductive hypothesis to cover any contracted list.
- **Sufficient at depth three, open.** It suffices to find **some**
  minimum-depth marking $M$ and a pair $e\subset M$ with
  $q_e^+\ge1/(n-2)$. The marking functional stays positive on the merged
  vector, reducing the closed depth to at most two, so DepthTwo bounds
  $T(s/e)$ by $2$. The corresponding assertion at every $d\ge3$ would
  give induction on depth, using the depth-preserving general-position
  reduction in LowDepth at each stage.
- **Necessary.** The exact bound at length $n-1$ implies, at length $n$,
  $(n-1)(n-2)\Pr(P\text{ simple and }e\text{ has sign }\pm)\le2$
  for either sign separately. The left side is the corresponding joint
  count divided by $(n-3)!$, so the implication also covers $p(s)=0$.
  At depth three this inequality already follows from DepthTwo for any
  nonparallel pair within a minimum-depth marking.

The [tied three-ray ear obstruction](007-merge-induction-and-run-balance.md#what-counting-ears-gives)
has $(n-2)\max_e q_e^+=35/36$. A checked general-position perturbation in
the verification script instead has $(n-2)\max_{e\text{ angularly adjacent}}
q_e^+=112/87$. The archive's first perturbation gives $1806/1345$ and still
has collinear disjoint subset sums. These examples concern individual
perturbations.

## Conical absorption

If $s_k=\alpha s_i+\beta s_j$ for $\alpha,\beta>0$ and independent $s_i,s_j$,
delete $s_k$ and replace $s_i,s_j$ by $(1+\alpha)s_i,(1+\beta)s_j$.
The resulting list is closed and uses only existing ray directions.

Two sufficient monotonicity statements remain open. The first asks for a
general-position list of length at least five to have **some** absorbable
step $k$ whose immediate angular neighbors can absorb it with $T$ preserved
or increased. This would give induction on length from the small cases and
general-position density. At least one absorbable choice exists because
the sums of consecutive pairs of angular gaps total $4\pi$.

The second asks for lists on $K\ge4$ distinct rays with no antipodal pair
to have **some** eligible ray and one label on each of that ray and its two
neighboring rays giving a nondecreasing absorption. Repeating decreases the
length while preserving the absence of antipodal rays. This reduces the
problem to the non-strict upper bound on three-ray lists. At three rays a
ray with at most two labels is covered by DepthTwo, since a functional can
isolate that ray. The remaining lists are the scope of the upper bound in
[R3](006-intermediate-conjectures.md#conjecture-r3-sharp-3-ray-necessary-sub-conjecture).
For the initial perturbation, move the distinct rays slightly to remove all
antipodalities. Hold the total weights on all but two linearly independent
rays fixed and solve for the other two weights by a continuous nonsingular
two-by-two system. They stay positive near the original rays. Rescale each
label proportionally to its ray's new total to maintain closure and use
openness of all original simple cycles.

The archive's assertion for a **prescribed** eligible ray fails as stated
for $K\ge4$. In G14 the six rays are singletons. Using zero-based labels,
the designated step $1$ lies between $0$ and $4$ and has a unique
absorption into them. Its normalized count falls from $11/6$ to $4/3$,
a ratio of $8/11$. A different choice attains $12/11$ times the original
count. The $(2,2,2)+1$ fixture from the archive has $T=8/5$, with best
absorption of the designated singleton attaining a ratio of $25/24$.

## Conditions on a smallest counterexample

If the conjecture fails, take a minimum-length counterexample and put it in
general position by the depth-preserving reduction. Its length is at least
nine and its depth is in the intermediate band. Every merge is admissible
and has $T(s/e)\le2<T(s)$. Thus both $q_e^\pm<1/(n-2)$ for every pair,
and $q_e^++q_e^-<2/(n-2)$. Summation over all pairs bounds the mean
number of strict ears by $\binom n2/(n-2)$ strictly from above.
Over the pairs in a minimum-depth marking of size $d$, the corresponding
ear and chord-safe means are strictly below $\binom d2/(n-2)$ and
$2\binom d2/(n-2)$.

Put $a_e=\Pr(e\text{ adjacent}\mid P\text{ simple})$ and
$b_e=a_e-q_e^+-q_e^-$. Then $b_e>a_e-2/(n-2)$. In particular, whenever
$a_e\ge2/(n-2)$, the pair must be blocked in a positive fraction of simple
orders. The [signed merge identity](007-merge-induction-and-run-balance.md#what-a-merge-comparison-has-to-count)
also gives
\[
B_e-L_e>(n-3)!\bigl((n-2)a_e-2\bigr)T(s),
\]
where $B_e=C(s)b_e$. Ruling out lists with $T>2$ and these local ceilings
throughout the intermediate band is equivalent to the exact conjecture.
A minimum-length counterexample would have all the ceilings, while the
exact conjecture precludes any list with $T>2$.

There is also an exact angular identity in general position. With
$h_i=\#\{j:\det(s_i,s_j)>0\}$ and $B$ the number of strictly enclosing triples,
\[
B=\binom n3-\sum_i\binom{h_i}{2}
 =\frac{n(n-1)(n+1)}{24}
  -\frac12\sum_i\left(h_i-\frac{n-1}{2}\right)^2.
\]
A non-enclosing triple has a unique clockwise-most ray with the other two
strictly in its left half-plane, and $\sum_i h_i=\binom n2$. For $n\ge24$,
the [informal range-retaining contraction bound](../2026-12-03/025-range-retaining-triples.md)
requires $B<20(n-1)(n-2)\ln(12F(d))$ on a counterexample, where
$F(d)=d(3+\ln(d(d-1)))$. The resulting constraint is on half-plane counts.
A deduction of narrow angular clusters would require a separate argument.

## Finite checks and numerical evidence

The archive's exact counts were reproduced and cross-checked by independently
enumerating labeled cyclic orders using integer segment parameters.

| Witness | Exact result and scope |
| :--- | :--- |
| G11 | At depth three, on $M=\{0,5,6\}$ the three positive counts are $(32,32,32)$ and the negative counts are $(0,22,16)$ out of $164$ simple cycles. Every pair falls short of the threshold for either sign, while the best merge in $M$ gives a ratio of $105/82$. |
| G12 | At depth three, a fixed minimum marking has mean ear count $85/89$ times the proposed average threshold. Its best pair exceeds the individual threshold by a factor of $100/89$. |
| G13 | The global unweighted ear-count lower bound fails, with exact mean $41/11$ against a target of $15/4$. The audit reproduces this ratio on a second witness satisfying full general position. |
| G14 | Both the universal-over-steps and prescribed-ray absorption criteria fail with ratio $8/11$ on a general-position list. |

G11 and G12 have collinear disjoint subset sums, even though their
individual steps are pairwise nonparallel. They exclude the corresponding
claims on degenerate lists. Their general-position versions remain open in
this audit. In G11, the sums on $\{4\}$ and $\{0,6\}$ are $(-350,-125)$ and $(658,235)$, which are parallel. In G12, the sums on $\{0\}$ and $\{3,5\}$ are $(-85,16)$ and $(425,-80)$.

The [exact verifier](../scripts/intermediate-reductions/verify_reductions.py)
checks the fixtures and the signed bounds for both classes.
The [fixed-seed numerics](../scripts/intermediate-reductions/mc_stress_tests.py)
reproduce the archive's seven families for the ear tests and two families
for absorption. The estimated best absorption ratios are about $1.539$
and $1.426$ on the multiscale and strip examples, respectively. The
multiscale fixture named for the generator parameter $d=4$ has actual depth
three. These are
selected maxima and the printed standard errors are for fixed comparisons.
The handoff also reported exploratory hill-climbing, with selected fixtures
archived and the search driver unavailable.

From the repository root, reproduce the exact and numerical runs in a
temporary directory:

```bash
scratch=$(mktemp -d)
cp notes/scripts/intermediate-reductions/* "$scratch/"
cd "$scratch"
cc -Wall -Wextra -Werror -O3 -shared -fPIC rwd_ext.c -o librwd_ext.so
python3 verify_reductions.py
python3 mc_stress_tests.py
```
