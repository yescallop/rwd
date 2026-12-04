# Return-drop charging with two large B steps

**Attribution:** Gemini 4 Neon, independently audited.
**Handoff base:** `7f6a67173ba00bb5f1fdd2f0f3812e4d0fbb1181`.
**Status:** PROVED-INFORMAL for the two-large-$B$ decomposition and the
restricted orbit bound. The unrestricted orbit bound remains OPEN.

Use the extended forward-return count $N_{\mathrm{ext}}$ and radial
homotopy of the [earlier transition audit](017-four-run-homotopy-and-branching.md).
Fix cyclic orders of normalized positive $A,B,C$ of sizes $3,k,k+2$,
with generic comparisons and $k\ge2$. Suppose $b_0=\max B>b_1$ and
$\sum_{j\ge2}b_j<\min C$. The orbit starts with total $2|\mathcal O|$.
If in addition
\[
 b_1+b_2<\min_i(c_i+c_{i+1}+c_{i+2}),
\]
where $b_2=0$ at $k=2$ and $C$ indices are cyclic, then its final total
is at most $2|\mathcal O|$. This allows genuine positive return drops,
including ones in the certified five-run trace.

## Cumulative decomposition

A gap with index $g$ is immediately after $c_g$. Write $P_j$ for
the peak immediately after $b_j$. Every $P_j$ with $j\ge2$ lies
strictly below $P_1$ and below any earlier empty gap after $P_1$:
the forward arc to it spends at least one $C$ length and gains only
from the small $B$ tail. For an empty gap before $P_1$, any such
peak reaching its level is preceded by $P_1$ reaching the same
level. Thus only $P_0,P_1$ can supply maximum or first-return tests.
The handoff asserted also that $P_j$ stays below $P_0$. That part
fails, for example with the obstruction fixture below when
$P_0,P_1,P_2$ occupy gaps $4,0,1$. The first-return argument needs
only the comparisons just given.

For the table, $q=(h-g)\bmod(k+2)$ ranges from $1$ to $k-1$, and
$d$ from $1$ to $k-q$. Define $U_1(d)$ as the sum of the $d$ consecutive
$C$ lengths ending at $c_g$, $U_2$ as the forward sum of $q$ lengths
after $c_g$, and $U_3(d)=1-U_1(d+1)-U_2$. Put $V_3=U_3(1)$ and
$W_3=1-c_{g-2}-c_{g-1}-c_g$. Write $B[1,s]=\sum_{j=1}^s b_j$.
Every row counts the indicated permutations of the three labeled $A$
lengths for every admissible index, provided the activation inequality
holds. The signed sum is the final total minus $2|\mathcal O|$.

| Term | Activation | Permutation condition |
| --- | --- | --- |
| $+G_1(g,h,d)$ | $B[1,d]>U_1(d+1)$ | $U_1(d)<x<U_1(d+1)$, $z<U_3(d)$ |
| $+G_2(g,h,d)$ | $B[1,d+q-1]>1-U_3(d)$ | $x>U_1(d)$, $U_3(d)<z<U_3(d-1)$ |
| $+H_2(g,h)$ | $B[1,q]>1-V_3$ | $x>U_2$, $y>V_3$, $z<c_g$ |
| $-L_0(g,h)$ | $b_1>c_g$ | $x>c_{g-1}$, $y>c_g$, $z<V_3$ |
| $-M_0(g)$ | $b_1>c_g$ | $x>c_{g-2}$, $c_g<z<c_g+W_3$ |
| $-M_1(g)$ | $b_1>c_{g-1}+c_g$ | $c_{g-2}<x<c_{g-2}+W_3$, $z<c_g$ |

To derive the rows, count the empty gaps strictly between $P_0$ and
$P_1$. Peak flips and empty-gap ties preserve the total, by the
earlier transition audit. At an isolated peak flip with one empty
gap on each side, the preservation map fixes $x$ and swaps $y,z$.
That swap changes parity, so the bound here counts both parities.

- With **zero** intervening empty gaps, $P_1$ occupies $g-d$,
  $P_0$ occupies $g-d-1$, and the empty gaps are $g,h$. The level
  at $g$ always exceeds that at $h$, by the small-tail hypothesis.
  Once $P_1$ is maximal, the cutoffs just after the flip are
  $x>U_1(d+1)$ and $z<U_3(d)$, with the middle return absent.
  When $P_0$ drops below $g$, the extension of the first cutoff
  disappears, changing it to $x>U_1(d)$. When $P_0$ drops below
  $h$, the third cutoff becomes $z<U_3(d-1)$. The corresponding
  height differences are $tB[1,d]-U_1(d+1)$ and
  $tB[1,d+q-1]-(1-U_3(d))$. These are the two $G$ rows.
- With **one** intervening empty gap, $P_0$ is at $g-2$, the
  first empty gap is $g-1$, $P_1$ is at $g$, and the other empty
  gap is $h$. Before the flip, $P_1$ reaching $g-1$ imposes
  $y<c_g$ with the other cutoffs $x>c_{g-1}$ and $z<V_3$,
  giving $L_0$. After the flip the empties are encountered at
  $h,g-1$. The return from $g-1$ uses $P_1$ with cutoff $z<c_g$.
  When $h$ rises above $P_0$ (and hence above $g-1$), the middle
  cutoff $y<V_3$ disappears, with $x>U_2$. This gives $H_2$.
- With **two** intervening empty gaps, $P_0$ is at $g-3$, the
  empty gaps are $g-2,g-1$, and $P_1$ is at $g$. As $P_1$
  reaches the second empty level, the third cutoff drops from
  $c_g+W_3$ to $c_g$. When $P_1$ reaches the first empty level,
  the first cutoff increases from $c_{g-2}$ to $c_{g-2}+W_3$.
  Both changes precede the peak flip. The two empty levels
  remain below $P_0$, so no return can drop after the flip.
  This gives $M_0,M_1$.

The cumulative formula applies to generic endpoint weights even
if wall parameters coincide. One can first perturb unrelated
coincidences while keeping all endpoint comparisons strict. The
strict thresholds above fix the order of relevant changes within
each cycle.

## Charging

Under the extra three-$C$ inequality, a sum $B[1,s]$ with $s\ge2$
cannot exceed any sum of $s+1$ consecutive $C$ lengths: the first
two $B$ lengths cost less than three $C$ terms, and the rest of
the $B$ tail costs less than a single $C$ term. Likewise no
$B[1,s]$ with $s\ge1$ can exceed $s+2$ consecutive $C$ terms.
Only $G_1(g,h,1)$ can be active. Then
$b_1>c_{g-1}+c_g$, $c_g<x<c_{g-1}+c_g$, $z<V_3$, and $y>U_2$.

- If $y>c_{g-1}$, charge to $L_0(g,h)$ using $(y,x,z)$.
- Otherwise $q=1$. If $q\ge2$, then
  $c_{g-1}>y>U_2\ge c_{g+1}+c_{g+2}$ contradicts the three-$C$
  inequality using $b_1>c_{g-1}+c_g$. If $z>c_g+c_{g+1}$,
  charge to $L_0(g+1,g-2)$ using $(x,z,y)$. At these indices its
  $V_3$ equals $c_{g-1}$, and its second coordinate exceeds
  $c_g+c_{g+1}$, excluding a collision with the first branch.
- In the remaining case $z<c_g+c_{g+1}$, the source is determined
  by $g$ and its permutation because $q=1$. Here $y<c_{g-1}$
  implies $x>1-c_{g-1}-c_g-c_{g+1}\ge c_{g-2}$. Keep the
  permutation and charge to $M_1(g)$ when $z<c_g$, or to
  $M_0(g)$ when $z>c_g$. For $M_1$ the upper bound on $x$
  follows from $x<c_{g-1}+c_g<b_1<1/2$. For $M_0$ use
  $c_g+c_{g+1}\le c_g+W_3$, since the four indicated $C$
  labels are distinct.

The branch targets are disjoint or have disjoint coordinate tests,
and each branch recovers the source from its target indices and
permutation. Thus the charge has multiplicity one. Any use for
actual simple-placement bounds at tied lengths needs only openness
of those placements along admissible generic perturbations. The
strict forward-return predicates themselves require conventions at ties.

Without the three-$C$ inequality, two partial charges still work.
For $G_1$ with $y>c_{g-1}$ use $(y,x,z)$ at $L_0(g,h)$.
The value $x$ determines $d$ by the disjoint intervals
$(U_1(d),U_1(d+1))$, and activation implies $b_1>c_g$ by
subtracting the small $B$ tail. When $b_0>1/2$, for $G_2$ with
$x>c_{g-1}$ use $(x,z,y)$ at the same loss index. There,
$z>U_3(d)>b_0$ and $y=1-x-z<b_1<U_3(d)\le V_3$ because
$x$ exceeds the small $B$ tail. Also $z>c_g$ since $U_3(d)>1/2$
is disjoint from $c_g$, and activation implies $b_1>c_g$
since its required $C$ sum contains $c_g$ and another term.
The disjoint intervals $(U_3(d),U_3(d-1))$ determine $d$.
In the first map the target's second coordinate is below $1/2$,
in the second above $1/2$. The remaining gains are unresolved.

## Exact checks

Run `python3 notes/scripts/all-k-return-drops/trace_checker.py --self-test`.
The checker reproduces eleven exact traces, including the five-run
$204/210$ endpoint and a case with twelve coincident candidate walls.
It distinguishes a zero-net exchange of surviving permutations from
the specific parity swap at an isolated peak flip. The self-test
checks the charge on 748 instances with 3,135 gains and no collisions.
The independently implemented cumulative formula is checked against
orbit counts on 879 generic endpoints at $k=2$ through $7$. The longer
numerical search in the handoff lacked its driver.

The $k=3$ fixture `k3_obstruction1_local_d2` supplies 12 gains
and only six loss slots at the proposed local targets with the same
second gap. In `k3_obstruction2_multi_bmax`, two different maximum
labels give four gains each on the same $C$ arc at $7/10$ and
$119/145$. This rules out identifying these events solely by
that arc when such an identification gives just one loss budget.
