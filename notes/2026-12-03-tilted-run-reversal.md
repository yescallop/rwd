# Unequal upward directions in the run-reversal injection

**PROVED-INFORMAL.** Fix a height coordinate. A closed labeled list
contains a distinguished step $u=(a,-H)$ with $H>0$, a nonempty set
$U$ of rising steps, and a set $T$ of other strictly descending
steps. Put $D=-\sum_{t\in T}t_y$. Suppose

1. every $q\in U$ has $q_y>D$;
2. for every nonempty subset $S\subseteq T$, the slope
   $\sigma(\sum S)$ is outside the open interval between the smallest
   and largest $\sigma(q)$, $q\in U$, where $\sigma(v)=v_x/v_y$.

Then $p(s)\le 2/(n-1)$. All widths, including $a$, may have either
sign or vanish. No position of $u$ next to a prescribed type is
required. Condition 2 is vacuous for parallel rising steps. For a
marking by three descending labels it involves at most three slopes,
those of the two secondary steps and their sum.

Use the [run-reversal injection](2026-12-03-dominant-drop-run-reversal.md).
Here a run is the possibly empty sequence of descending labels between
two consecutive **individual** rising labels in the residual cycle
after deleting $u$. Every insertion slot belongs to exactly one run,
endpoints included. The runs have disjoint vertex sets modulo the
period, even at consecutive rising labels. In a simple left-odd
insertion at $P_j$ the path from bottom $P_j$ to top $P_j-u$ again
has a connected middle portion in the open height band, with all
vertices of different runs strictly on the side
\[
                        f(P)>f(P_j),\qquad f(x,y)=Hx+ay.
\]
Indeed the vertices after the first rise and before the last have
height at least $\min q_y-D>0$ and at most $H+D-\min q_y<H$.
The middle portion starts at level zero on the first rise and ends
at $H$ on the last. If there is only one rise, these levels occur on
that same step. A sufficiently low regular slice crosses only the
distinguished descending step and the first rise. Their left-to-right
order gives the strict sign in the band for the left-odd sense.

Let $b,c$ be the rising labels immediately before and after the run
and put $L_q(x,y)=x-\sigma(q)y$. At level $H$ on $b$ and at level
zero on $c$ the middle path is weakly to the right of the corresponding
endpoint of $u$, strictly when the prefix or suffix, respectively,
is nonempty. The strict case follows from simplicity since a nonempty
piece drops strictly and places this visit before or after the join.
As each rise covers the whole vertical range of its incident piece,
avoidance of its line segment gives
\[
 L_b(P_i)<L_b(P_0)\quad(0<i\le j),\qquad
 L_c(P_i)<L_c(P_\ell)\quad(j\le i<\ell).
\]
For example the second inequality holds at $j$ by the bottom comparison.
Any change of sign along the suffix would hit $c$ again. A collinear
overlap with its incident edge is also incompatible with simplicity.
Use the period translation on the prefix for the comparison at the top.

Reverse the orders of the prefix and suffix as before. Write $Q_i$
for the resulting vertices. Now all vertices earlier than $j$ have
$L_b(Q_i)>L_b(Q_j)$, and all later ones have $L_c(Q_i)>L_c(Q_j)$.
If $j<j'$ were two preimage candidates on this same run, the increment
$v=Q_{j'}-Q_j$ would have $L_c(v)>0$ and $L_b(v)<0$. Since $v_y<0$,
this requires
\[
                          \sigma(b)<\sigma(v)<\sigma(c).
\]
But $v$ is the sum of a nonempty subset of $T$. Condition 2 excludes
the strict sandwich, including in the presence of slope ties. Two
different runs are incompatible by the opposing strict $f$ comparisons
as before: the inverse at one cut preserves its vertex and all vertices
on the other run. A unique slot recovers both reversed pieces, hence
the injection into the $(n-2)!$ residual cycles. Order reversal gives
the other sense.

In particular this gives open unequal-direction examples at exact
depth three for every $n\ge9$. Start with three right and three left
descending steps, one with a dominant drop, and $n-6$ upward steps
near vertical. At verticality choose the five secondary widths so no
nonempty subset sums to zero, with their total equal to the negative
of the distinguished width. These are finitely many proper exclusions
(the full subset already has nonzero width). Take all secondary drops
positive with total below the smallest upward height. By strict
separation of the finitely many slopes, both hypotheses persist under
sufficiently small closed perturbations of all vectors. The three
disjoint enclosing triples and a functional isolating just three
labels persist as well. These neighborhoods allow all rays to differ.
