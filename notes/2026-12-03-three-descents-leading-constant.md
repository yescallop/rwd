# A uniform leading constant of two when each rise covers either secondary

**PROVED-INFORMAL.** In the setting of
[separated secondary gaps](2026-12-03-separated-secondary-gaps.md),
assume only that every rise exceeds $\max(\delta_1,\delta_2)$.
Uniformly over all widths and all slopes,
\[
 p(s)\ \le\ \frac{2}{n-1}
       +\frac{32}{(n-1)(n-2)},\qquad n=m+3,\quad m\ge4.
\]
More precisely, with the ordered-quadruple count $N$ of that note,
\[
 (n-1)p(s)
 \ \le\ 2+\frac{32}{m+1}
        -\frac{2N}{m(m+1)(m-1)(m-2)}.
\]
Indeed each fixed cyclic order of the $m$ rising labels gives
$m(m+1)$ residual cycles. The combined surplus above two per image is
at most $32m$ from the same-gap and neighboring-gap placements, less
twice the number of doubly defective nonneighboring placements. That
last count averages to $N/[(m-1)(m-2)]$. Divide by $m(m+1)$ and use
the full-to-residual factorial ratio $n-1$. No slope-rank assumption is
needed to discard the nonpositive term. For slope ties first keep the
strictly counted quadruples under a sufficiently small generic closed
perturbation, preserving the height hypotheses and simple orders.

Thus the potential excess over the conjecture is already of order
$n^{-2}$ here. The exact counting problem in this regime concerns
only $4m$ placements per rising cycle (two secondaries together or
in consecutive gaps), against a known saving on nonneighboring
placements. Conditioning just on a rising cycle is justified for the
surplus estimate; the last displayed bound uses the average over
rising cycles.
