# Singleton conical absorption and the short-step limit

Status: REVIEW (Gemini 4 Neon, independently audited). The depth drop,
endpoint identity and short-step theorem are PROVED-INFORMAL. The
singleton absorption conjecture at exact depth three remains open.

Handoff base: 691cb9c268da730f2bbefd32c237ab0805d8de28. Run the
[exact verifier](../scripts/singleton-conical-absorption/verify_singleton_absorption.py)
and [search script](../scripts/singleton-conical-absorption/search_singleton_d3.py)
from the repo root. The verifier can emit the full fixtures with
`--json PATH`. Both scripts use the existing exact C counter.

## Depth and finite evidence

Write $C(s)$ for the simple oriented cyclic count and
$T(s)=C(s)/(n-2)!$ for a list of length $n$. On distinct non-antipodal
rays, any open half-plane marking exactly three labels contains three
consecutive rays $a,b,c$ in angular order. The span from $a$ to $c$
inside that half-plane is less than $\pi$, so $b$ can be absorbed into
its immediate neighbors $a,c$. The same functional then marks only
$a,c$, giving closed depth at most two. This argument compares depths;
the comparison of $T$ for these two lists is a separate question.

The [populated-ray witnesses W1–W5](019-conical-absorption-depth-three.md)
do not refute the singleton conjecture. The supplied tie-breaking
perturbations preserve their depths and admit improving absorptions.
For the exact $n=9$ perturbations of W1 and W2 the best ratio is
$21/17$. For the perturbed W3–W5 the best estimated ratios were
$1.3204$, $1.2942$, and $1.2917$ (200,000 samples per list and per move,
with separate draws for the source and target). Each best estimated
move had exact target depth two.

The verifier reproduces the following two exact-depth-three examples
and enumerates every eligible move. The strongest reproduced ratios
on these individual fixtures are as follows.

| Fixture | $n$ | $C(s)$ | Best absorption ratio |
| --- | ---: | ---: | ---: |
| S9 | 9 | 5,864 | $882/733$ |
| S10 | 10 | 38,806 | $25184/19403$ |

The bundled hill-climb searches a finite sample at $n=9$. The structured
suite checks three lists per size, exactly at $n=9,10$ and with 100,000
samples per list and move at $n=12,15$. The broader searches described
in the handoff were not bundled, so their reported minima do not
enter this audit.

## Endpoint identity

Fix a closed target list $s'$ of length $m=n-1\ge3$, with the
proper-union disjoint-subset determinant condition in
[general position](../../Rwd/LowDepth.lean#L99).
Write $t=A+B$ where $A$ and $B$ are positive multiples of two distinct
target steps $a,c$, and assume $t$ is noncollinear with every target
step. Form $s_\epsilon$ by adding $\epsilon t$ and subtracting
$\epsilon A,\epsilon B$ from $a,c$, respectively. For sufficiently small
$\epsilon>0$, these two modified steps still point along their original
rays. If $a,c$ bracket the ray of $t$ as immediate neighbors in
$s_\epsilon$, absorption returns exactly $s'$.

For a simple cyclic order $P'$ of $s'$, let $b(P';-t)$ count the
vertices at which $-t$ lies in the open positive cone of the two
directed incident steps. For all sufficiently small $\epsilon>0$,
\[
 C(s_\epsilon)=m\,C(s')-\sum_{P'\ {\rm simple}} b(P';-t),\qquad
 T(s')-T(s_\epsilon)
   =\frac{\sum_{P'\ {\rm simple}}(b(P';-t)-1)}{(n-2)!}\ge0.
\]

**Proof.** Fix a cyclic order of $s'$. Its extensions are the $m$
cyclic slots for the new label. As $\epsilon\to0$, every old vertex
tends to its target position, and the two vertices at the inserted
edge tend to the insertion vertex. The displacement of a partial
sum from the corresponding target partial sum is bounded by
$\epsilon(\|A\|+\|B\|+\|t\|)$.

Under the determinant condition, any nonsimple target has a transverse
intersection of two nonadjacent edge interiors. Adjacent old steps
cannot backtrack because they are nonparallel. An endpoint contact
with a nonincident edge would make a nonempty intervening subset sum
parallel to that edge, with proper union. A repeated vertex would
give a nonempty proper subset of steps summing to zero, which the
same condition forbids: the subset or its complement has size at
most $m-2$, so it can be tested against a singleton outside it.
A transverse crossing persists under small vertex displacements.
Hence no extension of a nonsimple target order is simple for
sufficiently small $\epsilon$.

For a simple target, disjoint compact edges have positive separation.
The insertion vertex also has positive distance from each edge not
incident to it. These distances ensure that the inserted short
edge cannot meet any remote edge and that disjoint target edges
remain disjoint. Its two new adjacent joins are nonparallel.
The only pair needing a test is the former incoming and outgoing
pair at the insertion vertex. In a frame rooted at the start of the
inserted step write them as $[-u_\epsilon,0]$ and
$[\epsilon t,\epsilon t+v_\epsilon]$, where $u_\epsilon,v_\epsilon$
are positive multiples of their target directions $u,v$.
The two segments meet exactly when
$-t=\tau u_\epsilon/\epsilon+\sigma v_\epsilon/\epsilon$ with
$0<\tau,\sigma\le1$. The coefficients on the rays are unique.
For $-t$ in the open cone the intersection parameters are positive
and $O(\epsilon)$, so they lie strictly within the segments for
sufficiently small $\epsilon$. Noncollinearity of $t$ with the old
edges rules out a boundary case. Finiteness of the orders and slots
allows one common positive threshold.

For a simple target polygon, lift the edge directions to real angles
$\theta_0,\ldots,\theta_m$ by using the signed exterior turns of
magnitude less than $\pi$. The total-turn theorem gives
$\theta_m-\theta_0=\pm2\pi$. For an angle $\phi$ of $-t$, the
signed count of crossings of angles $\phi+2\pi\mathbb Z$ along
these turn intervals telescopes to
$\lfloor(\theta_m-\phi)/(2\pi)\rfloor-
 \lfloor(\theta_0-\phi)/(2\pi)\rfloor=\pm1$.
No interval endpoint is on the reference ray. The unsigned count
is exactly $b(P';-t)$, so it is odd and at least one. Summing the
$m-b(P';-t)$ surviving slots and applying the two factorial
normalizations gives the identity. $\square$
[Formal total-turn theorem](../../Rwd/UmlaufsatzMain.lean)

The exact checker counts simple target orders independently in
Python and evaluates the deformation at specified positive rational
$\epsilon$. All four counts agree with the endpoint prediction.

| Fixture and removed label | $C(s')$ | Count at the tested deformation point | Endpoint gain in $T$ | Drift from the original to the tested point |
| --- | ---: | ---: | ---: | ---: |
| G14, $k=1$ | 8 | 32 | $0$ | $-1/2$ |
| G14, $k=5$ | 12 | 32 | $2/3$ | $-1/2$ |
| S9, $k=3$ | 972 | 5,628 | $7/30$ | $-59/1260$ |
| S9, $k=8$ | 1,008 | 5,808 | $26/105$ | $-1/90$ |

The endpoint result only controls a sufficiently short final
portion of a deformation. Losses before that portion can exceed
the endpoint gain, as the failing G14 absorption illustrates.

## An open family at exact depth three

Let the general-position target $s'$ have exact depth two and a
unique two-label marking $\{a,c\}$. Its two positive rays are
consecutive within a half-plane; its marking can be realized with
strict signs by a small rotation of the functional, since the rays
are distinct and non-antipodal. Choose the new ray of $t$ strictly
between $a$ and $c$ and apply the endpoint construction.

The marking functional now makes precisely $a,t,c$ positive.
Conversely, any functional marking at most two labels after
insertion must mark at least two in the target. Signs on old rays
are unchanged by the rescalings, so the target positives must
be $a,c$. Such a functional also makes $t$ positive, a
contradiction. Thus the new list has exact depth three and
$T(s_\epsilon)\le T(s')\le2$, the last inequality by DepthTwo.

There are targets of this kind at every length $m\ge8$. Start
with a closed list on three positively spanning rays with
populations $(2,3,m-5)$. Every unit functional is uniformly
positive on at least one representative direction: the maximum
of the three values has a positive minimum on the unit circle.
Under a small perturbation, that whole group stays positive.
Any marking of size at most two therefore consists of the same
two labels. A strict separator for the two-label ray persists,
and a further small zero-sum perturbation gives general position.
This supplies the target. All segment separation, transverse
crossing and cone sign conditions used in the endpoint proof are
strict for a sufficiently small fixed positive insertion. They
persist on a neighborhood of the target and new step. The
operation of adding back the middle step and adjusting its
neighbors is locally inverse to absorption with prescribed
angular order. Consequently this construction gives a relatively
open, full-dimensional family in the space of closed length-$n$
lists for each $n\ge9$.

The remaining singleton question is whether for some eligible ray
the endpoint gain always covers the net losses in the interior of
the deformation. The middle ray of a depth-three marking is
always an eligible depth-dropping choice.
