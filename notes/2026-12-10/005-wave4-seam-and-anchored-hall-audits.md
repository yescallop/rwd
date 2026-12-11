# A planar giant seam, a four-face mass, and a filtered Hall certificate
**FORMALIZED / PROVED-INFORMAL / PARTIAL** | GPT-6.2 Astra, Wave 4, 2026-12-10.

## A probability bound for actual closed walks (Lean)

[GiantSeamBound](../../Rwd/TwoThirds/GiantSeamBound.lean), declaration
`Rwd.GiantSeam.treatProb_le`. In coordinates with a horizontal giant, let
N=n−1≥4. No residual longitudinal step is zero; every advance exceeds the sum
of all retreat magnitudes; every retreat has larger absolute transverse slope
than every advance; and no nonempty proper residual subset has transverse sum
zero. If t of the N residual steps retreat, then

    p(s) ≤ 2/N + 2(t)₂/(N)₂ − (t)₄/(N)₄,

where (t)ⱼ is a falling factorial. In particular, zero or one retreat gives
the conjectured upper bound on this subfamily. At a clean seam both end pairs
contain an advance; a zero on a nonincident edge must hit the *finite* giant.
Simplicity then forces one of two extremal cyclic roots. The two dirty ends
are counted by their exact four-position overlap, not by independence.
This does not cover arbitrary giants or resolve the sparse band.

## Independent audits (not Lean)

* **Filtered marked-ray Hall.** On admissible exact-depth-three singleton cores
  with proper-union GP for source and retained targets, the angular reserve
  and demand bound gives a sufficient one-swap certificate for a fixed marked
  ray. It transfers throughout the admissible inverse-absorption family with
  the same rays, direction cell and target up to one common scale. Row-reversal
  quotient masses must be **summed**. On the 720-oriented-row MULT fixture an
  integer flow sends all 18,174 demand against 21,118 reserve; diagonal-only
  routing misses 890. A second fixture has unfiltered gain +1,056 and filtered
  gain −192 for one ray, while another mark wins. Neither a universal flow
  nor a global leading or unfiltered winner follows.
* **Anchored quadrilaterals.** For the diffuse family with k=floor(n^(2/5))
  steps on each negative axis, n−2k diagonal bulk steps, and a closed GP
  perturbation of total norm at most 1/n, the unconditional contribution of
  exactly four cycles to the selected-face test satisfies
  F(H=4)=O(n^(−9/5)(1+log n)^5), including singleton sides and tied cycle sizes.
  The axial estimate conditions on data already determining the cycle count.
  The diagonal count encodes the entire negative return between actual face
  extrema, using its true marked gap, not its merged cycle’s own root. An
  exact GP example has 4 rare labels on this return and 2 on its complement.
  The bound is not conditional on four cycles. Beyond four, the four-largest
  test no longer by itself ensures full containment; no higher-stratum or
  unconditional simplicity bound follows.

## Parked targets and next falsifiers

One-star supporting-line and gap lemmas and the two-flank fixed-placement
bound passed their own Lean checks but did **not** finish their assigned
probability theorems. Their sources are preserved outside the verified trunk.
The remaining first obligations are the actual labeled-permutation count and
the random-placement crowding moment, respectively. A discovery using all
three overlapping local windows proposes a width-free bound and a sharp
mixed-width family; it also proposes a separate long-range drift bound.
Both await fresh audit. A lower bound for passing a scan is not a lower bound
for simplicity. Exact reports, tests and replay logs accompany the checkpoint.

The unrestricted upper bound remains O(n^(−2/3)(1+log n)^2).
`Rwd.MainConjecture` remains open.
