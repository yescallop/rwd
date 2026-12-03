# Transverse drift tests at arbitrary distinguished slopes and scales

**PROVED-INFORMAL.** In the individual-drop regime let $v_i=f(R_i)$,
$w=f(t_1)+f(t_2)$, and define $F,K_\pm$ as in the
[near-extremal bound](2026-12-03-near-extremal-secondary-drift.md).
If the distinguished slope is outside the open secondary-slope
interval, the exceptional-placement surplus is at most
$32[34+7(K_-+K_+)]$, with no outside-slope term.

Indeed $f(t_1),f(t_2)$ have the same weak sign. Take a local cut,
including an interior slot, with underlying rising gap $k$. At a
distant rising vertex $j$ the forward transverse difference equals
$F_j-F_k-wd/m+z$, where $d$ counts forward rises and $z$ sums the
subset of secondaries traversed. The latter is between $0$ and $w$
in either order. Therefore $|-wd/m+z|\le |w|$. Comparing to a
distant minimum or maximum as in the previous proof forces $k$ to
be in the corresponding band. Every local cut is covered by this
argument. Nonlocal cuts require support.

More generally suppose $w\ne0$ and $g$ disjoint rising pairs differ
in their $v$ values by at least $\gamma|w|$, $\gamma>0$. Then
\[
 \frac{\mathbb E K_\pm}{m}\le
 3\sqrt{1+\lfloor 2/\gamma\rfloor}\,(g+1)^{-1/4}.
\]
In the Boolean-chain proof of the near-extremal bound, the target
interval can now contain at most $1+\lfloor2/\gamma\rfloor$ points
of a maximal chain. The probability bound before taking the outer
square root picks up exactly that factor. All pair orientations and
the averaging over the uniform arc length are unchanged.

Consequently for bounded opposite tail ranks and $m\to\infty$, a
sequence violating the conjecture must satisfy
\[
       \sup_{0<\gamma\le1}\gamma^2\,g(\gamma)=O(1),
\]
where $g(\gamma)$ is the maximum disjoint-pair count at threshold
$\gamma|w|$. Otherwise take a subsequence on which that product tends
to infinity. The displayed band fractions go to zero, while the
[singleton deficit](2026-12-03-distinguished-slope-deficits.md)
saves order $m$. If the distinguished slope is inside the interval
use the previous bound with its bounded outside-slope term; if it
is outside use the first paragraph. The centered case was already
closed. This is a necessary condition on a putative counterexample,
and the [two-outlier family](2026-12-03-opposite-tail-drift-obstruction.md)
illustrates why the coarse constant-scale test can fail.
