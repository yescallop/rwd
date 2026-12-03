# Counting a moving singleton defect on one rising cycle

**PROVED-INFORMAL.** In the three-descent setting with every rise
larger than either secondary drop, fix the rising cycle and the gap
of $t_2$. Move $t_1$ over gaps distinct and nonneighboring to that
fixed gap. Among the gaps strictly bracketing $\sigma(t_1)$, take
any $a$ with the same direction of slope change. Together they have
at most $\max(a,2)$ successful insertions of $u$ if $a>0$.

Each singleton defect must itself be cut, giving two slots. Both
slots require the same traversal sense: the comparisons on the two
ends of a one-label run in the [tall-rise argument](2026-12-03-three-descents-tall-rises.md)
give left for an increasing bracket and right for a decreasing one.
For a left-odd successful slot its transverse coordinate
$f(P)=(-u_y)P_x+u_xP_y$ is strictly smaller than at every vertex of
another run. The [separation argument](2026-12-03-separated-secondary-gaps.md)
gives this under the individual-drop height threshold. Negate $f$ for
right-odd candidates.

Delete $t_1$ as well and put $w=f(t_1)$ with the chosen sign of $f$.
The resulting period has transverse displacement $-w$. Consider
two candidate gaps in their order in one lift, with transverse
coordinates $F,G$. Inserting at the first gives endpoints $F,F+w$
and external comparison value $G+w$. Inserting at the second gives
endpoints $G,G+w$ and external comparison value $F$. If the higher
endpoint at the first works and either endpoint at the second works,
then
\[
 F+\max(0,w)<G+w,\qquad G+\min(0,w)<F.
\]
Addition contradicts $\max(0,w)+\min(0,w)=w$. The same contradiction
holds with the higher endpoint at the second. Thus either a single
gap supplies every success (at most two), or each gap supplies at
most one. The strict inequalities also handle $w=0$. This count
uses one fixed cycle with the moving label removed, without treating
different residual cycles as independent.
