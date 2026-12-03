# Range-retaining triple contraction

Status: FORMALIZED (Gemini 4 Neon, based on commit 48f9045).

[Rwd.StepList.treatProb_le_rangeRetaining](../../Rwd/RangeRetaining.lean#L1909)
formalizes the [audited product bound](../2026-12-03/025-range-retaining-triples.md).
For $n,d\ge3$, depth at most $d$, and an integer $t\ge0$ with $10t<n$,
write $N=n-2t$, $F(d)=d(3+\ln(d(d-1)))$, and let $B$ count strictly
origin-enclosing triples. Then
\[
p(s)\le
\min(1,2F(d)/(N-1))\,
\frac{\exp(-65tB/[54n(n-1)(n-2)])}{1-10t/n}.
\]
The [triple-rich corollary](../../Rwd/RangeRetaining.lean#L1982) proves the
exact upper bound for $n\ge24$ if
$B/((n-1)(n-2))\ge20\ln(12F(d))$.

The [marked-chord mass count](../../Rwd/RangeRetaining.lean#L454)
extracts the fixed-depth counting estimate for the chord and horizontal
mass tests alone. This lets it apply to contracted walks even when
contraction creates intersections. The two marked chord steps and two
extremum vertices survive on at least $n-10t$ cyclic shifts. Counting
over the unit orders and interior triple orders then combines the
chord estimate with bad-triple avoidance. The perturbation lemma
keeps both the simplicity count and the strict triple count from decreasing while
moving to a general-position list of depth at most $d$.

The exact conjecture remains open in the rest of the intermediate-depth band.
