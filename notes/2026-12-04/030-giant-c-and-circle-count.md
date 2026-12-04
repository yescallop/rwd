# All-population giant-C bound and a circle-count identity

**Attribution:** Gemini 4 Neon, independently audited.
**Handoff base:** `7f6a67173ba00bb5f1fdd2f0f3812e4d0fbb1181`.
**Status:** PROVED-INFORMAL for the giant-$C$ bound and the two-label
count. The general forward-only bound is OPEN.

## Fixed-order model

Normalize positive lengths on the three rays as
$(-a_i,-a_i)$, $(b_j,0)$ and $(0,c_ell)$ with each family of
lengths summing to one. Use fixed cyclic orders with populations
$(r,k,M)$, $M=r+k-1$. The model places one $BA$ pair in a shared gap
of $C$, then $r-1$ single $A$ steps and $k-1$ single $B$ steps in
the other gaps. Include all $r$ and $k$ label rotations. Write
\[
 N(r,k)=M\binom{M-1}{r-1}=r\binom{M}{r}.
\]
In coordinates $(v,y)=(x-y,y)$, the $A$ segments are vertical and
the $B$ segments horizontal. The count `dbl` requires the shared
gap to be both the maximum of $v$ in the residual $BC$ cycle and
the maximum of $y$ in the residual $AC$ cycle. The count
`dbl+noAB` also forbids intersections between non-extremal $A,B$
segments. The forward-only variant tests a pair when the $B$
step is later than the $A$ step, starting at the shared gap.
At $r=3$ these recover the placement model of
[the four-run reduction](015-four-run-pooled-count.md) and its
forward-only relaxation.

### Swap and reversal

Reverse the traversal of the polygon, which negates its increments,
and then swap the two coordinates $(v,y)$. This carries old $A$ steps
to new $B$ steps and old $B$ steps to new $A$ steps, and reverses
the cyclic order of $C$. The reversed pair at the root again has
order $BA$ in the new labels. The exchange of coordinates preserves
the two maximum requirements and segment intersection. A forward
pair also maps to a forward pair: both its role order and traversal
order reverse. Thus all three counts are preserved by
$(A,B,C)\mapsto(B^{\mathrm{rev}},A^{\mathrm{rev}},C^{\mathrm{rev}})$.

## Giant-C bound

For generic lengths and $r\ge2$, if $c_*:=\max C>1-\min A$, then
$\mathrm{dbl}\le N(r,k)$ for every $k\ge1$. By swap and reversal the
same holds under $c_*>1-\min B$ for $k\ge2$. For $k=1$, the sole
$B$ gap always supplies its maximum and each $A$ rotation gives
one root, so the ceiling holds directly.

Index the gaps starting immediately after the giant $C$ step.
The first occupied $A$ gap is the unique $AC$ maximum: relative to
its height, every later candidate has gained at most $1-c_*$ in
$C$ length and lost at least one $A$ length, which exceeds
$1-c_*$. Therefore the shared gap must precede the first $A$-only
gap. If the latter is at index $m$, the indices $0,\ldots,m-1$
are all occupied by $B$ and $1\le m\le k$.

Fix the $A$-only gaps and a $B$ rotation. Its maximum is unique.
For $m<k$, a maximum in the first $m$ gaps must beat the height
at the last occupied $B$ gap. From that gap to the candidate,
the traversal crosses $c_*$ and gains at most the sum of the first
$m$ $B$ lengths. This sum must exceed $c_*$. For $m=k$ the same
necessary inequality is automatic because the prefix is the whole
$B$ list. This separately handles the shared gap coinciding with
the last $B$ gap, where the strict height comparison does not apply.

For each cyclic starting label $j$, let $L_j$ be the least prefix
length of $B$ exceeding $c_*$. The number of choices of the other
$r-2$ $A$-only gaps when the first is at $m$ is
$\binom{k+r-2-m}{r-2}$. Including all $A$ rotations and summing
first over $m\ge L_j$ gives
\[
 \mathrm{dbl}/r\le\sum_j g(L_j),
 \qquad g(i)=\binom{k+r-1-i}{r-1}.
\]

Since $c_*>1/2$, for every two starting labels at least one of
the two complementary cyclic intervals has total at most $c_*$.
If the forward interval from $j$ to $j'$ has this property, then
$j'$ lies among the $L_j-1$ successors before the first crossing
of $c_*$. For any $s$ starting labels, their successor sets
therefore use at least $\binom{s}{2}$ directed incidences between
them. Sorting the $L_j$ yields
$\sum_{i=1}^s L_{(i)}\ge s(s+1)/2$. In particular, for every
$u<k$,
\[
 \sum_j (u+1-L_j)_+
 \le\sum_{i=1}^k(u+1-i)_+.
\]
Indeed, sum the sorted inequality over the indices where the
summands on the left are positive. The decreasing, discretely
convex $g$ is a constant plus a nonnegative linear combination of
these hinge functions. Its negative successive slopes are
$\binom{k+r-2-i}{r-2}$, which decrease with $i$. Thus
$\sum_j g(L_j)\le\sum_{i=1}^k g(i)=\binom{M}{r}$, proving
the bound.

### Consequence for all three-ray populations

For the original normalized $(3,a,b)$ list with $3\le a\le b$,
suppose
\[
 \max C>1-\max(\min A,\min B).
\]
The [word collapse](013-pooled-count-beyond-three-runs.md) for
pairs of interior $C$ gaps preserves this strict condition:
the maximum $C$ length and the minimum $B$ length cannot decrease
when positive blocks are summed. The fixed-order bound therefore
applies to each collapsed instance, every cyclic order, both
$A$ orders and both walk orientations. It gives pooled mean at
most four on these marked pairs. Theorems E and F of the
[compensation audit](010-compensated-three-run-count.md) yield
$p(s)\le2/(n-1)$ and $q_3(s)\le2(m-3)/(m(m-1))$ with $m=a+b$.
This holds at tied lengths by perturbing within the strict
giant-step hypothesis and preserving the finitely many simple
placements.

## Circle counts for two A labels

For a finite circular point set $S$ and a generic length $u$,
the multisets of numbers of points strictly within distance $u$
ahead of and behind the various points are equal. To see this,
translate the open arc of length $u$ around the circle. At the
starting points of upward jumps, the counts immediately before
the jump are the backward counts. Immediately after downward
jumps they are the forward counts. In each integer level the
numbers of upcrossings and downcrossings agree. Consequently the
multiset of forward counts at length $1-u$ is the multiset
complement of the counts at length $u$ relative to $|S|-1$.

At $r=2$, take $S_B,S_C$ to be the circular cumulative sums of
$B,C$, of sizes $k$ and $k+1$. Let $p_j(u),q_e(u)$ count successors
within length $u$ and let $E(u)$ be the number of pairs $(j,e)$
with $p_j(u)\ge q_e(u)$. Multiset complementation gives
\[
 E(u)+E(1-u)=k(k+1),
\]
because the complementary comparison is
$k-1-p_j(u)\ge k-q_e(u)$, exactly $p_j(u)<q_e(u)$.

A residual cycle is indexed by its empty gap $e$ and first $B$
label $j$ after it. Put the non-extremal $A$ step of length
$u$ at $e$. A passing word cannot return to $v(e)$ before spending
$u$ in $C$ length in the forward walk. Before the shared peak,
such a first return would be on a non-extremal horizontal
$B$ segment whose $y$ value is inside the vertical $A$ segment.
At the shared peak itself the $C$ length spent equals
$u-y(e)>u$, with the shared root at height zero and $y(e)<0$
by the strict $AC$ maximum. Thus every $B$ prefix after $e$
corresponding to a $C$ prefix shorter than $u$ has sum less
than that $C$ prefix. The condition gives $p_j(u)\ge q_e(u)$;
if all $k$ $B$ labels occurred within such a prefix they would
have sum one, a contradiction. For the two choices of $u$,
namely $a_0$ and $1-a_0$, the passing count is bounded by
$E(u)+E(1-u)=N(2,k)$. Swap and reversal give the analogous
bound at $k=2$ and in particular an alternative proof of the
known $M_2\le4$ bound.

## Exact and numerical checks

Run `python3 notes/scripts/independent-breakthrough/verify_all.py`.
It checks the swap, circular identities, giant-$C$ counts, marked-ray
finalists and the exact obstructions. The handoff gave two different
counts for weaker giant-step thresholds. Its supplied exact witness
satisfies both $\max C>1/2$ and $\max C>1-a_{(2)}$ (second-smallest
$A$ length) and gives $\mathrm{dbl}=33>30$, with both crossing-filtered
counts equal to eight. The dominant-$B$ pointwise comparison also
fails at $r=k=2$, with $231/250>89/125$ at the fifth sorted rank.
The circle identity averages over starting labels. For example,
with $B=(375,625)/1000$, $C=(288,76,636)/1000$ and $u=49/100$,
fixing the first $B$ label contributes two passing $C$ starts
at each of $u,1-u$, exceeding the budget of three for that label.

The included floating-point driver checks $(r,k)=(3,3),(3,4),
(3,5),(3,6),(4,4)$, with 40 starts and 150 proposals each. Its
reported maxima of the forward-only count are $30,60,105,168,140$.
These are numerical results. The wider reported search ranges
were not included in this driver. Proving a bound of $N(3,k)$ for
the forward-only count for all $k$ would settle the remaining
depth-three three-ray families. The $k=5$ case alone would settle
all $(3,5,b)$ by the [five-run payoff](026-five-run-pooled-count.md).

The marked-ray search is supplementary. Its saved exact finalist
ratios are $2569/2391$ for the union average, $364/333$ for the
unique-marking average, and $896/823$ for the minimum of the per-marking
maxima. These are separate finite objectives. The report's statement
that the union average is open is superseded by the
[exact union counterexamples](028-marked-ray-union.md). To rerun
the marked-ray search with the shared exact counting engine:

```bash
independent_build=$(mktemp -d)
gcc -O3 notes/scripts/independent-breakthrough/search_marked_absorption_n9.c \
  notes/scripts/intermediate-reductions/rwd_ext.c -lm -o "$independent_build/search"
"$independent_build/search"
```
