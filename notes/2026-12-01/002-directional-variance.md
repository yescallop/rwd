Status: PROVED-INFORMAL (OpenAI Codex, GPT-6.2 Astra; independently audited). Pending Lean formalization.

# Directional-variance exponential bound, critical-depth obstruction, and strictness at depth two

For any spanning closed list \(s = (s_1,\ldots,s_n)\), let
\[
Q=\sum_{i=1}^n s_i s_i^T,\qquad
K=\frac{1}{\max_i s_i^TQ^{-1}s_i}.
\]
Then, for an explicit absolute \(c>0\),
\[
p(s)\le 32e^{-cK}.
\]
The reciprocal \(1/K\) is the largest fraction of the squared mass of any linear projection carried by a single step. Thus any sequence with \(p(s)\ge n^{-a}\) must have a label carrying at least \(c/(\log 32+a\log n)\) of some projected sum of squares. This proves exponential suppression for diffuse lists even at depth \(\Theta(\sqrt n)\).

We also record an explicit critical-depth family on which the metric estimate is vacuous and the full planar marked-supporting-edge event has probability \(\Omega(d/n)\), and a strict depth-two bound when both extreme slope classes contain at least two labels (plus a geometric test for the remaining cases).

## 1. The directional-variance bound

The bound admits a useful deletion form. Set aside labels \(J\), compute \(Q,K\) on the retained labels, and write \(v_i=Q^{-1/2}s_i\) and \(\mu=\sum_{i\notin J}v_i\). Assume the retained vectors span. Put
\[
A=100,\qquad C=(400A)^2,\qquad \gamma=\tfrac14 e^{-2(100A)^2}.
\]
For every integer \(B\ge2\) satisfying
\[
CB\le K,\qquad |J|\le B/2,\qquad \|\mu\|^2\le B,
\]
one has
\[
p(s)\le (1-\gamma)^{B-|J|}+4Be^{-B}+6Be^{-K/128}. \tag{1}
\]
Taking \(J=\varnothing\) and \(B=\lfloor K/C\rfloor\) proves the displayed all-list theorem with \(c=\gamma/(4C)\). For \(K\ge2C\), use \(B\ge K/(2C)\) and \(Be^{-B}\le e^{-B/2}\). For smaller \(K\), use \(p\le1\). Collinear closed lists have \(p=0\) by backtracking. The constants are very small, so the gain is asymptotic.

**Proof.** Give every label an independent uniform clock on \([0,1]\). Clock order is a uniform permutation. Reveal the clocks of \(J\), then partition the first half of the time interval into \(B\) equal intervals. At least \(B-|J|\) contain no discarded clock. In each such interval we test for a crossing entirely inside that portion of the walk.

At a left endpoint \(a\), let \(R\) be the unseen retained labels, \(S_R=\sum_Rv_i\), and \(Q_R=\sum_Rv_iv_i^T\). Call the history good if
\[
\|S_R\|\le2\sqrt B,\qquad Q_R\succeq I/4.
\]
The probability of any bad history is at most \(4Be^{-B}+6Be^{-K/128}\). Indeed, at fixed \(a\), the remaining indicators are independent Bernoulli variables of mean \(1-a\). A centered weighted sum with weights \(b_i\) has two-sided tail at \(z\) at most \(2e^{-2z^2/\sum b_i^2}\). This follows by bounding the second derivative of each log moment generating function by \(b_i^2/4\), the midpoint bound for its tilted variance, and optimizing exponential Markov. For each coordinate of \(S_R\) the squared weight sum is one. Use \(z=\sqrt{B/2}\) and \(\|(1-a)\mu\|\le\sqrt B\). For each of the three entries of \(Q_R\) the squared weight sum is at most \(1/K\), since \(\|v_i\|^2\le1/K\) and \(\sum_i v_iv_i^T=I\). Use \(z=1/16\). The resulting operator error is at most \(1/8\) around a mean of \((1-a)I\succeq I/2\). Sum over the endpoints.

Fix a good history at an interval free of discarded clocks. Each remaining clock has probability \(q=1/[2B(1-a)]\) of falling there. Divide the interval into three equal phases. Prescribe the mean displacements
\[
(D_1,D_2,D_3)=\frac A{\sqrt B}\big((4,0),(-2,-2),(0,4)\big).
\]
To realize this mean path, temporarily change label \(i\)'s phase probabilities from \(q/3\) to
\[
\frac q3(1+v_i\cdot\theta_j),\qquad
\theta_j=Q_R^{-1}(3D_j/q-S_R).
\]
Allocate the residual probability to later times, keeping clocks independent and conditionally uniform inside each part. Since \(1/(2B)\le q\le1/B\),
\[
\|\theta_j\|\le4(24A+2)\sqrt B\le100A\sqrt B,\qquad
|v_i\cdot\theta_j|\le1/4.
\]
All probabilities are positive. The mean path follows the prescribed three segments linearly.

Under this tilted law the expected supremum deviation from the mean path is at most \(7/\sqrt B\). To see this, subtract an independent copy inside the supremum by Jensen. Independently swapping each label's two clocks permits independent random signs on the differences. By the triangle inequality it suffices to bound one signed copy and double. Conditional on its clocks, that copy is a sequence of independent signed vectors. If their squared lengths sum to \(V\), the chance the running norm reaches \(z\) is at most \(V/z^2\). After first reaching \(z\), the remaining centered additions cannot decrease the conditional expected squared norm. Integrating \(\min(1,V/z^2)\) gives \(2\sqrt V\). The resulting bound for the original deviation is
\[
4\sqrt{\sum_R\|v_i\|^2\Pr(i\text{ in interval})}
\le4\sqrt{3q}\le7/\sqrt B.
\]

With tilted probability at least \(1/2\), the uniform error is below \(A/(4\sqrt B)\). In units of \(A/\sqrt B\), the first phase then stays in \(|y|\le1/4\) and the third in \(|x-2|\le1/4\), including their interpolating segments. Each arc's endpoints lie strictly on opposite sides of the other strip. They intersect by finite parity. Indeed, the parity of first-arc crossings of a downward vertical ray from the third arc starts even and ends odd. Away from the first arc it cannot change, since passing an internal vertex abscissa either preserves a crossing or changes the count by two. The first endpoints lie outside the vertical strip. If the arcs were disjoint, compactness would allow a generic perturbation preserving disjointness and the endpoint clearances, so ties present no exception.

Finally let \(L\) be the tilted likelihood ratio. Writing \(h_j=v_i\cdot\theta_j\), one label's second likelihood moment is
\[
1+\frac q3\sum_jh_j^2+
\frac{(q\sum_jh_j/3)^2}{1-q}
\le 1+\frac{2q}{3}\sum_jh_j^2.
\]
Multiplying over labels and using \(Q_R\preceq I\) gives \(\mathbb E L^2\le e^{2(100A)^2}\). Cauchy–Schwarz therefore gives crossing probability at least \(\gamma\) under the original clocks. Iterating conditional survival **with good histories** costs a factor \(1-\gamma\) at each tested interval. Adding the probability of any bad history proves (1). This step accounts for dependence between intervals. \(\square\)

## 2. A planar obstruction at \(d\asymp\sqrt n\)

Let \(d\ge4\), \(b=d^2\), \(m=2b+1\), and \(n=m+d\). Take \(d\) marked horizontal steps \((a_j,0)\) of total length \(T\). Give all \(m\) other steps first coordinate \(-T/m\), with heights \(+1\) on \(b\) labels and \(-b/(b+1)\) on \(b+1\). The list closes. Its three ray counts are \(d,b,b+1\), so its depth is \(d\).

For **every** choice of positive \(a_j\), the probability of an actual strictly supporting rightward marked edge is at least
\[
\frac{d(m-1)}{(n-1)(n-2)}.
\]
Indeed, every cyclic order of the unmarked steps has a unique maximum-height gap. A nonempty height-balanced subset must use the two heights in their full coprime ratio. The \(d\) marked labels occupy a uniform weak composition in the \(m\) gaps. The maximum gap contains exactly one with probability \(\binom{n-3}{m-2}/\binom{n-1}{m-1}\). That single edge has every other vertex strictly below its supporting line. The lower bound persists under sufficiently small closed perturbations by strictness over finitely many orders. The depth persists as well, since every unit normal has at least \(d\) strictly positive projections, uniformly by compactness, and the horizontal witness has strict signs.

Two choices isolate the difficulty.

- **Diffuse flux.** If \(a_j=1\), all lengths are comparable and \(K\ge d\). Indeed \(Q\) is diagonal with \(Q_{xx}\ge d,\ Q_{yy}\ge b\), and each unmarked leverage is at most \(d/m^2+1/b\le1/d\). Thus simplicity is exponentially suppressed in \(d\) even though the marked supporting edge occurs with probability of order \(d/n\).
- **Concentrated flux.** If \(a_1=1\) and \(a_{j>1}=d^{-2}\), the same supporting event has the same probability, but \(K\le Q_{xx}<2\). Even the deletion test (1) cannot help. Keeping the giant leaves \(K<2\). Removing it requires \(B\le n/(2C)\), since always \(K\le n/2\), and \(|J|\le n/(4C)\). At least \(3m/4\) unmarked steps then remain. Their negative horizontal drift leaves a retained horizontal sum of modulus at least \(1/2\), while the retained squared horizontal mass is at most \(T^2/m+d^{-3}<4/m\). Cauchy–Schwarz gives \(\|\mu\|^2\ge m/16>B\).

This obstructs combining the metric test with the **existence of the full planar marked supporting chord**. It gives no lower bound on simplicity itself.

The earlier sharp families pass the same audit. In Remark 6.8 the giant carries a fraction tending to one of the squared first-coordinate mass at critical depth. In the two-axis family, \(x-y\) annihilates the unit diagonals and leaves the two giants dominant. Both have bounded \(K\). A regular unit \(n\)-gon, in contrast, has \(Q=(n/2)I\) and \(K=n/2\), with \(K\ge n/3\) under sufficiently small perturbations.

## 3. Strictness at depth two

Use the trunk's open depth-two normalization with marked pair \((\alpha,0),(0,\beta)\). Reverse the other \(m=n-2\) vectors, writing them as \(z_i\) with \(w=x+y>0\). Let \(l\) count those with \(z_y<0\), and \(h\) those with \(z_x<0\). If \(l,h\ge2\), then
\[
p(s)\le\frac2{m+1}-
\frac{2l(l-1)h(h-1)}
{\min(l,h)\,m(m+1)(m-1)(m-2)}.
\]

**Proof.** On the periodic downward graph use ordinate \(f=\alpha y-\beta x\) over \(w\). The two classes have slopes below \(-\beta\) and above \(\alpha\), respectively. The verified charging proof gives each vertex capacity two among the \(m(m+1)\) placements per cyclic order. A separated placement charged at a slot requires its incident graph pieces to straddle the slot line, of slope \(s=-\beta\) or \(s=\alpha\). The two near-end differences have signs given by \(-\epsilon(f'_- -s)\) and \(+\epsilon(f'_+ -s)\). Thus straddling requires the two slopes on the same side of \(s\).

At a low-to-high transition neither separated charge is possible. To receive both adjacent charges, the graph must stay above the upper wedge: it starts strictly above and cannot touch it again. That wedge has strictly positive relative height \(\min(\alpha w,\beta(\alpha+\beta-w))\) throughout the open period. The transition must therefore be the **unique global minimum** of \(f\). If there are \(Z\) such transitions, at least \((Z-1)_+\) charges are lost. High-to-low transitions give a separate loss by the unique global maximum.

In a uniform labeled cycle, two prescribed disjoint oriented adjacencies occur with probability \(1/[(m-1)(m-2)]\), by contracting them. Distinct overlapping low-to-high adjacencies cannot coexist. Consequently
\[
\mathbb E[Z(Z-1)]
=\frac{l(l-1)h(h-1)}{(m-1)(m-2)}.
\]
Use \((Z-1)_+\ge Z(Z-1)/\min(l,h)\), count both kinds of transition, and divide by \(m(m+1)\). \(\square\)

There is a further test even when one class has size one. Choose a high step \(u\) and low step \(v\). If
\[
\left(u+\sum_{i\ne u,v}[0,z_i]\right)\cap\{x\ge0,\ y\le\beta\}\ne\varnothing,
\]
then \(p(s)\le 2/(n-1)-1/(n-1)!\). Start the period with \(u\), end with \(v\), and sort the intervening steps by increasing graph slope. At any fixed intervening abscissa this gives the lowest ordinate attainable even with fractional steps, by transferring horizontal length to lower slopes first. Lowering the ordinate at fixed abscissa increases \(x\) and decreases \(y\). Hence this path hits the stated quadrant, where \(f\) is at or below the upper wedge. The transition loses a charge in at least one of the \((m-1)!\) cyclic orders, giving the gap.

What remains at depth two is to exclude lists that evade this test for every choice of marked pair and transition. For the primary objective, the outstanding case is more specific than angular depth alone: a polynomially likely simple walk must concentrate directional variance, and removing the responsible labels must either preserve concentration or create enough drift to defeat (1).
