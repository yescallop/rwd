# Existential conical absorption fails at depth three

Status: REVIEW (Gemini 4 Neon, independently audited). The exact
counterexamples falsify existential conical absorption, even on four
rays at exact depth three. The geometric lemmas and the conditional
reductions below are PROVED-INFORMAL. The two modified monotonicity
statements remain open.

The handoff was based on commit 9667756f509378d6c5c994a8f4e32ec4319b70c7.
The [exact verifier](../scripts/conical-absorption-d3/verify_counterexamples.py)
constructs all fixtures and enumerates every eligible label triple.
The optional JSON output records every triple and count.

```bash
python3 notes/scripts/conical-absorption-d3/verify_counterexamples.py
python3 notes/scripts/conical-absorption-d3/search_and_stress.py
```

## Statement and exact witnesses

For a closed list $s$ of $n$ nonzero planar steps, let $C(s)$ count
simple oriented cyclic orders and $T(s)=C(s)/(n-2)!=(n-1)p(s)$.
Conical absorption chooses a label $k$ and one label each, $i,j$,
on its ray's two neighboring distinct rays. When
$s_k=\alpha s_i+\beta s_j$ with $\alpha,\beta>0$ and $s_i,s_j$
linearly independent, delete $k$ and rescale $s_i,s_j$ by
$1+\alpha,1+\beta$, respectively. The operation preserves closure
and retains the directions of the surviving steps.

The proposed reduction asked for **some** eligible triple with
$T(s')\ge T(s)$ for every list of depth at most three on at least
four distinct rays with no antipodal pair. The following exact
counts disprove it. The earlier [prescribed-ray obstruction G14](009-intermediate-reductions.md#conical-absorption)
is weaker: its designated ray fails, while another ray succeeds.

| Fixture | Rays | $n$ | Exact depth | $C(s)$ | Eligible triples | Best absorption ratio $T(s')/T(s)$ | Best same-ray merge ratio |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| W1 | 4 | 9 | 2 | 8,160 | 24 | $84/85$ | $21/17$ |
| W2 | 7 | 9 | 2 | 8,160 | 7 | $84/85$ | $21/17$ |
| W3 | 4 | 12 | 3 | 3,930,048 | 54 | $20350/20469$ | $8900/6823$ |
| W4 | 4 | 13 | 3 | 44,317,440 | 72 | $37939/38470$ | $9999/7694$ |
| W5 | 5 | 13 | 3 | 44,328,960 | 42 | $15191/15392$ | $9999/7696$ |

Here is the shortest exact depth-three fixture in the handoff:
\[
  (0,7)^{\times 2},\ (0,700),\ (-7,0)^{\times 2},\ (-700,0),\
  (102,-136)^{\times 3},\ (136,-102)^{\times 3}.
\]
Only the two southeast rays are eligible. The multiplicities give
$3\cdot3\cdot3=27$ triples on each. Reflecting in $y=-x$ exchanges
the two rays and also exchanges the vertical and horizontal rays.
In each half of the choices, selecting a tiny neighbor on an axis
gives $C(s')=390{,}720$, and selecting the giant gives
$C(s')=388{,}128$. Thus the best $T(s')$ is $407/378$, below the
original $6823/6300$. In W2 every **eligible** ray is a singleton.
Its two ineligible rays each have population two.

The verifier uses determinants to test cyclic ray order and
eligibility and Cramer's rule to compute each absorption exactly.
Closed depth is checked by evaluating the signs of all steps
for boundary lines through each ray in both orientations. The
intervening sign cells cannot decrease the minimum because a
functional moved to a boundary only loses positive contributions
from steps on that boundary. For these spanning zero-sum lists
every nonzero functional has a positive step. This matches the
definition used in [Lean](../../Rwd/HighDepth.lean#L48).

For counting, fix one label as the cyclic root. The C implementation
enumerates multiset words and multiplies by the factorial of each
remaining multiplicity to count distinct labels of the same vector.
Nonadjacent closed segments must be disjoint and adjacent ones can
meet only at their shared endpoint. The latter test amounts to
excluding an adjacent antiparallel pair. The independent Python
counter uses pairwise disjoint half-open segments, the
[alternative Lean criterion](../../Rwd/Equivalences.lean). The two
exact counters agree on G14 and W1–W3 before and after every
absorption. W4 and W5 use exact C counts with a sampling comparison
against the Python criterion. The checker also enumerates all same-ray
merges. Each best merge in W1–W5 combines a tiny and a giant step on
an ineligible axis ray and lowers the depth.

## Four-ray geometry and a near-sharp lower bound

A spanning zero-sum list has all consecutive angular gaps below
$\pi$. Otherwise a nonzero supporting functional would be nonnegative
on all steps and positive on at least one. A ray is eligible exactly
when the sum of the two gaps incident to it is below $\pi$. With four
rays, the sums at opposite indices add to $2\pi$ and neither sum equals
$\pi$ because the flanking rays are not antipodal. There are therefore
two adjacent eligible rays and two adjacent ineligible rays.

Map the ineligible rays in counterclockwise order to $(0,1)$ and
$(-1,0)$ by an orientation-preserving linear map. Eligibility of
the first remaining ray says the second lies before the positive
horizontal axis. Eligibility of the second says the first lies
strictly after the negative vertical axis. Thus both are in the
open fourth quadrant. In this form the depth is the minimum of the
two axis populations and the total fourth-quadrant population. Each
of the three counts is attained by a separating functional. Any
functional positive on neither axis ray is positive on the entire
fourth quadrant. The same reasoning shows that if there are more
fourth-quadrant rays, each of them is eligible and both axis rays
remain ineligible. Absorption can rescale steps on either axis,
but it cannot reduce either axis population.

For a quantitative example, put $d-1$ unit steps and one size-$M$
giant on each axis ray. Let the $k$ fourth-quadrant steps each
advance $x$ and decrease $y$ by more than $2d$, with the lengths
chosen to close the list. For fixed $d\ge2$ and $k\ge2d$,
\[
 T(s)\ \ge\ 2\prod_{j=1}^{2d-2}\frac{k-j}{k+j}
 \ =\ 2-O(d^2/k).
\]
To count these walks, start with the vertical giant and take the
horizontal giant next. Order the $k$ southeast steps arbitrarily
and insert the $2d-2$ unit steps into distinct interior gaps between
them. Every unit step is either one unit left or one unit up.
Nonconsecutive southeast segments have disjoint ranges of the
coordinate $x-y$, since each long step increases it by more than
$4d$ and all the short steps together decrease it by only $2d-2$.
Each unit step's $x-y$ range overlaps only its two neighboring
long segments. For consecutive long segments separated by a unit
step, one can use the coordinate unchanged by the unit step:
their ranges in that coordinate share only a boundary value, at
which their endpoints are distinct. The unit step meets each
neighbor only at its own endpoint. With no intervening unit step
the two long segments meet only at their shared endpoint.
Except at its start, the return chain stays strictly below $y=M$.
It stays strictly to the left of $x=0$ until its last endpoint. For $y$, the first long decrease dominates all
unit rises, and for $x$, the final long increase dominates all
remaining unit left steps. Thus the giant edges cause no
additional intersections. Reversing the order gives an equal
disjoint class of simple orders with the horizontal giant directly
before the vertical one. Dividing the resulting
$2k!(k-1)_{\underline{2d-2}}$ orders by $(k+2d-2)!$ proves the bound.

This is a lower bound for the starting family. It yields
$\liminf T(s)\ge2$ as $k$ grows with $d$ fixed. Comparing the
actual probabilities after an absorption requires a separate
argument, since the move changes neighbor lengths as well as the
number of steps. The exact finite witnesses establish that
comparison for W1–W5.

## Modified reductions that remain open

- **Absorption or a same-ray merge.** Ask for one of these moves
  to preserve or increase $T$ on every depth-at-most-three list
  with at least four non-antipodal rays. Both moves decrease the
  length, retain surviving directions, and cannot increase closed
  depth. Iteration would reach depth at most two or a
  three-ray list of exact depth three. The depth of a spanning
  three-ray list is its minimum ray population: each ray can be
  isolated, and a nonzero functional has at least one positive
  ray by closure. This would give the desired reduction to
  $(3,a,b)$. The merge option repairs all five witnesses.
- **All-singleton absorption (CA-ADJ).** Ask for nondecreasing
  absorption only with distinct non-antipodal rays. This is the
  singleton version of the [earlier open absorption reduction](009-intermediate-reductions.md#conical-absorption).
  A depth-at-most-three list can first be perturbed to general
  position without increasing depth or decreasing $p$, using the
  [existing perturbation reduction](../../Rwd/LowDepth.lean#L5917).
  Thereafter one absorption deletes exactly one ray and keeps
  the remaining directions distinct and non-antipodal, so it can
  be repeated without further perturbation. It would suffice to
  prove this claim at exact depth three for $n\ge9$, since depth
  at most two and $n\le8$ are already covered. The reproducible
  singleton searches here reached only $n=8$.

The [stress script](../scripts/conical-absorption-d3/search_and_stress.py)
also runs the four-ray scan and a targeted four-profile test of the
combined-move proposal. On those four profiles the smallest best
combined ratio was $28/23$. These sampled comparisons give no
general monotonicity bound.
