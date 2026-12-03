# Exact conditional budgets with one or two occupied vertical gaps

**PROVED-INFORMAL.** Let $k\ge3$ transverse steps of arbitrary signed
widths all have strictly negative vertical increments. Insert positive
vertical steps to form a closed list. Conditional on any attainable
multiset of the $k$ gap heights with one or two occupied gaps, the
probability of simplicity in each traversal sense is at most
\[
                         \frac{e}{k(k-1)},
\]
where $e$ is the number of empty gaps. With one occupied gap the bound
is attained whenever the transverse widths have no proper nonempty
zero subsum. In particular this settles $e=4,5$ at arbitrary unequal
widths in the six-step three-ray model, with no dominance hypothesis.

First assume the stated no-zero-subsum condition. If only one gap is
occupied, coalesce its string to a single upward edge. Removing this
edge leaves a strictly descending open path, so the path is embedded
and lies wholly within the vertical range of the removed edge.
Simplicity is exactly the requirement that all interior vertices have
abscissas strictly on the same side of that edge: changing sides forces
a contact within its height range. A uniform root of the transverse
cycle must therefore be its unique horizontal minimum or maximum.
There is one root of each kind among $k$ slots, giving $1/k$ per sense.

For two occupied gaps fix the two masses $A,B>0$ and tag them even
if equal. Take a fresh uniform oriented cycle of just the $k$
transverse labels and the two individual vertical labels of heights
$A,B$. The latter are adjacent with probability $2/(k+1)$. Conditional
on adjacency their coalescence gives the preceding one-gap law, hence
exactly $2/k$ simple probability for both senses combined. Conditional
on nonadjacency the two tags occupy distinct uniformly chosen gaps of
a uniform transverse cycle. This is exactly the desired conditional
law after coalescing each vertical string, by exchangeability of gap
words independently of the transverse order. The fresh list has at
most two strictly positive vertical increments, so the proved
depth-at-most-two upper bound gives total simple probability at most
$2/(k+1)$. Writing $P$ for the nonadjacent conditional simple fraction,
\[
  \frac{2}{k+1}\frac{2}{k}+\frac{k-1}{k+1}P
       \le \frac{2}{k+1},\qquad
                  P\le\frac{2(k-2)}{k(k-1)}.
\]
Order reversal preserves both masses and exchanges the two senses.
For ties of horizontal subsums, perturb only the transverse widths in
their sum-zero hyperplane. Proper nonempty zero subsums can be avoided,
while all originally simple orders persist. The sampling probabilities
and masses are unchanged. This perturbation before subtraction matters:
the one-gap contribution that is subtracted must be a lower bound.

With signed vertical drops on the transverse steps the residual path
can leave the height interval of the single vertical edge. The equality
used in the subtraction was proved here only for downward transverse
steps.
