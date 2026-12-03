# An averaged obstruction for vertical cap area

**OBSTRUCTION.** For three parallel upward steps and unit downward drops,
the signed vertical flux in every right-hand cap can have the required
sign in more than \(1/(n-1)\) of all oriented orders. This happens at
exact depth three after averaging over every downward cycle.

Fix a downward cycle and order its distinct gap abscissas
\(x_{(1)}>\cdots>x_{(m)}\). Let \(D(X)\) be the total downward drop
strictly right of \(X\), counting the fraction of each edge in this
half-plane. Let \(H_j\) be the total upward height at the first \(j\)
gaps. For a left-odd simple polygon, the net vertical rise right of a
regular cut is the length of the odd part of its vertical section. Indeed
the crossing signs alternate, and summing the rises on the portions right
of the cut gives the heights of leftward crossings minus those of
rightward crossings. The resulting section length is positive between
the extremes. At an interior gap abscissa there is an edge strictly
crossing the cut. To see this, delete that gap vertex from the downward
cycle. The remaining path has abscissas on both sides, no other gap at
the cut, and a crossing in an edge interior. Simplicity isolates this
crossing from every other intersection there, so the section length has
a positive one-sided lower limit. At the minimum cut, its limit is
nonnegative.

It follows that \(H_j>D(x_{(j+1)})\) for \(1\le j<m-1\) and
\(H_{m-1}=m\). These are also sufficient for positive cap flux at every
regular interior cut, since \(D\) increases strictly when the cut moves
left. For the first insertion to be at the maximum one uses the same
positivity just to the left of the maximum.

For prescribed heights \(u,v,w\) in spatial gap order (preserving
within-gap order), put \(K(t)=\#\{i:D(x_{(i)})<t\}\). The first
insertion must be at rank one. The second has rank at most \(K(u)\)
and the third at most \(K(u+v)\). These conditions give exactly
\[
 K(u)K(u+v)-\binom{K(u)}2
\]
weakly ordered placements passing the displayed tests. This also enforces
an empty minimum gap since \(u+v<m\). The labels in spatial gap order
are uniform and independent of the uniform weak composition. Distinct
labels of equal height still give separate permutations.

Take downward increments \((a,-1)\) for \(a=(8,-11,13,-17,19,-12)\)
and upward heights \((1/3,1/3,16/3)\). The three positive and three
negative abscissa increments can be paired to make three disjoint
strictly origin-enclosing triples with the upward labels. The vertical
functional has exactly three positive steps, giving exact depth three.
Among the \(8!=40320\) oriented cycles, exactly **5042** pass the strict
left-cap tests, against the proposed budget of **5040**. The right-cap
tests have the same count by reversal and require an insertion at the
opposite extremum and an empty maximum gap, so the two events are disjoint.
The excess concerns the cap tests alone.

Here is a finite exact check. The histogram maps the count on a downward
cycle to the number of such cycles.

```python
from collections import Counter
from fractions import Fraction as F
from itertools import permutations

a = (8, -11, 13, -17, 19, -12)
h = (F(1, 3), F(1, 3), F(16, 3))
hist = Counter()
for tail in permutations(a[1:]):
    v = a[:1] + tail
    x = [sum(v[:i]) for i in range(6)]
    assert len(set(x)) == 6
    edges = list(zip(x, x[1:] + x[:1]))
    D = [sum(min(1, max(0, F(max(p, q)-t, abs(q-p))))
             for p, q in edges) for t in x]
    def K(t):
        return sum(z < t for z in D)
    count = 0
    for u, v2, _ in permutations(h):
        k = K(u)
        count += k*K(u+v2) - k*(k-1)//2
    hist[count] += 1
assert hist == {30:14, 32:4, 40:10, 42:64, 44:10, 52:4, 54:13, 56:1}
assert sum(c*f for c, f in hist.items()) == 5042
```
