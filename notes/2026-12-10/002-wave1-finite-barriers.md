# Wave 1: three exact finite barriers

**Status:** DEAD-END (only the shortcuts below). **Attribution:** GPT-6.2 Astra,
discovered by three Wave 1 workers and rechecked independently by the architect.
**Baseline:** de25a24587532cebf0c9a351da46893ddc9f19d5.
The Wave 1 export carries the reports and independent replay
(ctrl/evidence/wave1_finite_recheck.py). No Lean theorem or probability frontier changes.

## Fixed-order 3H: neither one skeleton nor this splice has the required capacity

Use canonical rays A=(1,0), B=(0,1), C=(-1,-1), with the indexed positive weights below.
3H means strict positivity (including interior left values at jumps) of all three
CDF differences in [XRay3H](../../Rwd/ThreeRay/XRay3H.lean).

- For A=(711,298), B=(403,114,492), C=(590,419), fix the cyclic B/C order
  B0 C0 B1 B2 C1. Its pre-label y-heights are (0,403,-187,-73,419). Before each
  of the pairs of slots {0,2} and {2,3}, both labeled A phases are valid.
  Thus the count on this fixed skeleton is 4, not bounded by choose(3,1)=3.
  This does not refute the bound summed over interleavings.
- For A=(30,31,39), B=(91,2,7), C=(92,5,3), the two cyclic words
  B0 C0 A0 B1 A1 C1 A2 B2 C2 and B0 C0 B1 C1 A0 B2 A1 C2 A2 are both 3H.
  In the two-star decomposition B0 H C0 P A0 I1 A1 I2 A2 Q, the map retaining H,
  the A labels and middle color strings but concatenating the two outer
  tail color strings P Q sends both to A0 B A1 C A2 B C. This kills that
  injection without the tail-order restrictions, not the 3H inequality.

## Marked absorption: don't cancel capacity locally before transport

Use the [MU-internal weight fixture](../2026-12-07/053-depth3-wint-disproof-and-oneshortrise-pivot.md)
with source indexed in this order:
(91883,8577),(634,93),(6910,1858),(765158,296762),(-6,5),(-494518,342799),
(-139,52),(-695747,-243489),(-50635,-46608),(376460,-360049).
The marked union is (7,8,9). A row is an oriented cyclic order after deleting the whole union.
Fix row rho=(0,1,2,6,3,5,4), with one exchange of adjacent unmarked labels
(including across the root) allowed. The row contains 62 simple source cycles;
the corresponding target counts for the three absorptions are (4,6,6).
Thus the row's net capacities d=(n-2)b-a are (-30,-14,-14).
In the closed one-swap neighborhood the total positive net capacities are (20,4,6).
Any convex weighting leaves strictly positive netted cut excess: (10,10,8) in
the three pure columns. Without netting, retain every spare slot of each simple
target (n-2 minus its surviving lifts) and count orphan demand separately.
The same cut then has excess (-188,-110,-118). This one cut refutes
premature local cancellation, not full-reserve one-swap Hall or winning absorption.

## Short rise: four Rn cuts alone do not force the Q3 signs

Use consecutive residual labels P,d1,d2,N,S,Q,E,X with increments
(9,9),(1,-7),(-7,-8),(-22,22),(-16,4),(-29,25),(39,14),(25,13),
and add the vertical closing step (0,-72). The list closes and has exact depth 3.
The cuts before indices 0,1,2,3 in that cyclic word Rn are simple, and no cut
in its preceding Lg word X,S,d1,d2,P,N,Q,E is simple. Both drop slopes lie strictly
between P's and N's slopes, with P_x>0>N_x. Here the five-step x-sum W+S_x=-35,
but Y=(N+d1+d2)_y=7 and Z=(N+d1+d2)_x-(P_x/P_y)Y=-35.
Four Rn hits and this sum condition therefore do not suffice even on this real
straddling list. The fixture does not satisfy the Lg-hit premise and does not
refute the archived master key. It makes no claim about deficit flags.
