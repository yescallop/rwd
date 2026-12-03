# Empty endpoint words in the alternating-chord argument

**BUG-FOUND in an auxiliary proof.** The use of Lemma 1.1 with the
roles of words and core steps exchanged in Cases 2 and 4 of Theorem 1
of [heavy-core suppression](2026-12-02-heavy-core-suppression.md)
can underestimate the conditional probability for the complementary
arc. A corrected bound of the same harmonic order follows below. The
[unconditional audit](2026-12-03-sub-sqrt-n-audit.md) and the
[two-thirds bound](2026-12-03-two-thirds-bound.md) require only the
valid word-weight count from that source.

## A complementary arc consisting of one actual edge

Let $s=1$ denote the number of core labels in the complementary arc.
Suppose its two assigned words are empty. The actual arc is a single
edge $c$, parallel to the chord, so it has no intermediate vertices.
Its strict one-sided test on actual intermediate vertices passes with
probability one on either specified side, even after randomizing the
two empty tags. The proposed $1/(s+1)$ bound is $1/2$. In the artificial
three-entry projected walk $(0,0,0)$ the intermediate zeros correspond
to the two endpoints of the chord itself. Lemma 1.1 correctly excludes
that walk from its strict positivity event. The asserted implication
from strict support to that event fails.

For a concrete Case 2 polygon take the cyclic steps
\[
  u=(1,3),\quad c_1=(-3,2),\quad z=(-4,-3),\quad
  c_2=(2,-2),\quad c=(4,0).
\]
Use the four $c$-type labels (including $u$) as core, and the one tail
label $z$ after $c_1$. The convex polygon has its three other vertices
strictly above the horizontal chord complementary to $c$. The long
arc starts with $u$ and ends with $c_2$, both positive for the horizontal
marking, while $z$ is negative. The gap after $u$ and both gaps beside
$c$ are empty. A sufficiently small generic closed perturbation retains
strict convexity and all these signs, and its complementary chord is
still parallel to the sole actual edge. The counterexample is to the
conditional factor in the proof; the final numerical inequality of
the auxiliary theorem need not be false.

## A replacement factor

For an arc of $s\ge1$ core steps with $s+1$ exchangeable words in
independent order, whose projected total is zero, the actual one-sided
test costs at most
\[
                     1/(s+1)+2/s\le5/(s+1).
\]
For the event with both endpoint words nonempty, all intermediate
alternating boundaries are actual interior positions. Empty internal
words only duplicate interior positions. Hence the strict event of
Lemma 1.1 bounds this branch unconditionally by $1/(s+1)$. For a
specified empty first word, condition on its tag, omit it and group
the $s$ remaining words with their preceding cores. Conditional on
the pairing these blocks are in uniform linear order. Every internal
block boundary is strictly internal in time because both sides contain
a core step. Strict cyclic root uniqueness costs at most $1/s$.
An empty final word uses the reverse grouping. Each bound is multiplied
by an endpoint-emptiness probability at most one. For $s=0$ simply
bound the complementary test by one, discarding a zero chord.

Use this factor in Cases 2 and 4. Case 1's complementary estimate
can be applied directly to its proof's grouped boundaries: averaging
the slot of $u$ makes the $s$ blocks uniform, and every block has a
real core label. Thus the strict test at internal grouped boundaries
holds even with empty endpoint words. The marked arc in Cases 1
and 4 starts and ends with core steps, so its internal alternating
boundaries are actual intermediate positions. The boundary terms and
the grouped estimates in Case 3 are unaffected. Using the source's
case sums, the harmonic coefficients in Cases 1 through 4 can be
taken as $4,10,2,40$ respectively, and the singleton/boundary terms
still contribute at most $6$. This gives the coarse repaired bound
$(6+56H_{k-2})d_\phi(C)/(k-1)$. If the marking functional vanishes
on a step, at most one such label exists by general position; tilt
toward the side making it negative to preserve all strict positive
marks, then avoid the finitely many subset-sum normals. The original
constant $(6+16H_{k-2})$ is left unverified by this repair.
