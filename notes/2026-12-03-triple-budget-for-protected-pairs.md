# The triple budget improves the exponent to three fifths

**PROVED-INFORMAL.** $p^*(n)=O(n^{-3/5}(1+\log n)^2)$.

Every protected pair forms a strictly enclosing triple with **every**
tail label, by the definition of its positive cone. A triple so counted
has a unique tail label, so the number $M$ of protected unordered pairs
is at most $B/(n-k)=O(n\log n)$ in the low-triple regime, at any of
the cuts in the [seven-twelfths proof](2026-12-03-seven-twelfths-bound.md).

For either endpoint projection, charge each protected pair to its
larger flank as in that proof. At most $2k$ pairs are charged to a
given numerical rank, since there are two sign classes. The total number
of charges is $M$, whence $\sum r^{-1/2}=O(\sqrt{kM})$. Indeed ranks up
to $M/k$ cost $O(\sqrt{kM})$, and the larger ranks cost at most the
same; if $M<k$ simply use $M$. The empty-neighbor bound is now
\[
 O\big((e^2/k^3)\sqrt{k n\log n}\log(2+k)\big)
     =O\big((k/n)^{3/2}(1+\log n)^{3/2}\big).
\]
Everything else in that proof still applies: the angular cost is
$O(k^{-1}(1+\log n)^2)$, and both nonempty outer words cost
$O(k^{2/3}(1+\log n)^2/n)$. Taking $t=\lceil n^{3/5}\rceil$ and
$k=d+2t$ balances all three powers.
