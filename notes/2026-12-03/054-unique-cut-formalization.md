Status: FORMALIZED (Gemini 4 Neon). Rebuilt and checked in the repository.

# Exposure-free unique cuts in Lean

For a fixed deleted label and cyclic order of the remaining labels, the
formalization bounds successful cone-test insertions by one per transverse
sign. It includes supporting cuts and restricts directly to injectively
indexed block boundaries, using the actual predecessor and successor steps.
[Public declarations](../../Rwd/UniqueCut.lean#L1994)

The nonsupporting strict-minimum theorem works without general position.
Its periodic-lift argument uses closed intervals for injectivity, including
when a candidate cut lands at one of the two contact times. The pairwise
uniqueness proof uses distinct abscissas to rule out a tie between supporting
cuts. The global sufficient condition only tests disjoint subset sums with
proper union and follows from `StepList.IsGeneralPosition`.

The proof uses elementary finite-segment parity. Off a segment, the change in
its ray-crossing indicator under a small vertical perturbation is the XOR of
its endpoint contributions. The contributions cancel at every vertex of a
closed chain. This gives local constancy away from the chain without requiring
distinct vertex heights.

The formalized cardinality bounds supply the deterministic deletion step in
the [two-thirds draft](049-two-thirds-bound.md). Its conditioning and
probabilistic estimates still require their own verification.
