Status: PROVED-INFORMAL (Gemini 4 Neon, audited & refined).

# Non-Supporting Exposed Edges: I-Arc Sweep, Heavy-Core Reduction, and Local-Crossing Obstruction

**Summary.** We analyze the single remaining event in
[exposed-corner-reduction.md](2026-12-02-exposed-corner-reduction.md) needed to
break the \(1/\sqrt{n}\) barrier for `Rwd.MainConjecture` unconditionally:
a prescribed exposed vertex \(v_b\) (\(b \in \operatorname{int}(I)\)) having an
incident **non-supporting** edge \(u\) from either the deterministic angular
set \(J_0\) (\(|J_0| = O(n^{1/2-\alpha}\ln n)\)) or the heavy core set
\(H_{\mathrm{core}}\) selected from the unordered multiset of tail gap words.
We establish three elementary results (all formalizable without the Jordan
Curve Theorem):

1. **\(I\)-Arc Convex-Hull Sweep (Theorem 1):** Sweeping \(b\) across
   \(\operatorname{int}(I)\) from the clockwise boundary tangent \(b_-\) to the
   counterclockwise boundary tangent \(b_+\) shows that on every simple
   polygon, either there is a strictly supporting hull chord with **both**
   endpoint steps in \(J_0\) (probability \(O(n^{-1/2-\alpha}\ln^2 n)\)), or
   there exists an exposed vertex \(w_j\) on the \(I\)-arc of
   \(\partial\operatorname{conv}(P)\) whose incident edges form a **protected
   core pair**. In addition, any non-supporting \(J_0\) edge at a fixed \(v_b\)
   forces an \(I\)-directed supporting hull chord, and testing both \(b_-\)
   and \(b_+\) eliminates all single-vertex \(I\)-arcs.
2. **Heavy-Core Threshold Optimization and Opposite-Gap Crossings (Theorem 2):**
   Replacing \(H = \sqrt{k}\) by \(H = k^{1-\varepsilon}\) in
   [exposed-corner-reduction.md](2026-12-02-exposed-corner-reduction.md) keeps
   the light-light protected corner bound at
   \(O(n^{-1/2 - \varepsilon/64 + 3\alpha})\) while slashing the heavy-label
   count from \(O(n^{1/4 + (5/2)\alpha})\) to
   \(|H_{\mathrm{core}}| = O(n^{\varepsilon/2 + 3\alpha})\). Consequently,
   **any** polynomial conditional suppression \(O(k^{-\beta})\) (\(\beta > 0\))
   on a single heavy label given the unordered word multiset and its empty gap
   closes the heavy-core case completely. Direct opposite-gap crossings already
   suppress near-saturated hubs.
3. **Sharp \(\Omega(n^{-1/2})\) Local-Crossing Obstruction (Theorem 3):**
   At exact Tukey depth \(d \ge \lfloor \sqrt{n}/4 \rfloor\) and triple count
   \(B = O(n^2)\) surviving the exact \(t\)-cut of
   [exposed-corner-reduction.md](2026-12-02-exposed-corner-reduction.md), a
   **single** fixed non-supporting label \(u \in J_0\) can be incident to
   \(v_b\) with **no edge of the polygon crossing \(u\)** with probability
   \(\Omega(n^{-1/2})\). Thus any proof closing the remaining event must use
   global simplicity away from \(u\) (or multi-tangent persistence).

Unconditionally proving \(p^*(n) \le C n^{-1/2 - \delta}\) remains **OPEN**,
reduced to two self-contained elementary problems stated in Section 4.

---

## 1. Setup and Notation

We work in the general-position reduction of
[exposed-corner-reduction.md](2026-12-02-exposed-corner-reduction.md). Let
\(s = (s_1, \dots, s_n)\) be a closed list of \(n\) vectors in \(\mathbb{R}^2\)
in general position (no two steps collinear, no proper nonempty subset sum
zero, no two disjoint proper subset sums collinear). If the fraction of
origin-enclosing triples is at least \(40(\ln n)/n\), the trunk disjoint-triple
bound gives \(p(s) \le n^{-1}\). Otherwise the count of origin-enclosing
triples satisfies \(B = O(n^2 \ln n)\), and a minimizing horizontal coordinate
has \(d = O(\sqrt{n \ln n})\) positive steps and \(m = n - d\) negative steps.

Fix \(\alpha \in (0, 1/64)\) and \(t = \lceil n^{1/2 + \alpha} \rceil\) (for
large \(n\) so \(2t < m\)). Order the \(m\) negative-\(x\) steps by slope
\(y/x\), and place the lowest \(t\) and highest \(t\) negative-\(x\) steps into
the **core** \(C\) together with all \(d\) positive-\(x\) steps, giving core
size \(k = d + 2t \asymp n^{1/2 + \alpha}\). The remaining \(n - k\)
negative-\(x\) steps form the **tail** \(T\), whose directions lie in a closed
angular interval \(I_{\mathrm{tail}}\) of width strictly less than \(\pi\).
Let \(I = -I_{\mathrm{tail}}\) be the opposite closed angular interval, and let
\[
  J_0 = \{i \in \{1, \dots, n\} : s_i \text{ points into } I\}.
\]
As in [simultaneous-hull-witnesses.md](2026-12-02-simultaneous-hull-witnesses.md),
each \(i \in J_0\) is positive in the minimizing coordinate (hence
\(J_0 \subset C\)) and forms at least \(t(m - t)\) origin-enclosing triples, so
\[
  |J_0| \le \frac{B}{t(m - t)} = O(n^{1/2 - \alpha} \ln n). \tag{1}
\]
A core pair \((u, v)\) is **protected** if \(u, v \in C\) are linearly
independent and their open positive cone \(\{\lambda u + \mu v : \lambda, \mu > 0\}\)
contains all of \(I\) (equivalently, contains \(-w\) for every \(w \in T\)).

For any generic direction \(b \in \operatorname{int}(I)\) avoiding all step
lines and nonzero proper subset-sum directions, put \(y_b(p) = \det(b, p)\).
On a simple polygon \(P\), the elementary ray-parity exposed-turn sign
([marked-maximum-gap-swap.md](2026-12-02-marked-maximum-gap-swap.md)) selects a
unique exposed vertex \(v_b\) on the supporting line parallel to \(b\) whose
incoming step \(u\) and outgoing step \(v\) strictly positively span \(b\):
for counterclockwise (odd-on-left) polygons, \(v_b\) is the unique minimum of
\(y_b\), with \(\det(b, u) < 0 < \det(b, v)\) and \(\det(u, v) > 0\); for
clockwise polygons, \(v_b\) is the unique maximum of \(y_b\) with reversed
signs. Without loss of generality we write proofs for counterclockwise
polygons; clockwise polygons follow by reflection.

---

## 2. Sweeping the I-Arc of the Convex Hull (J_0 Reduction)

Choose two generic directions \(b_-, b_+ \in \operatorname{int}(I)\) avoiding
all step lines and proper subset-sum directions such that:
- \(b_-\) lies strictly counterclockwise of the clockwise boundary ray of \(I\),
  with no ray of \(J_0\) strictly between that boundary ray and \(b_-\);
- \(b_+\) lies strictly clockwise of the counterclockwise boundary ray of \(I\),
  with no ray of \(J_0\) strictly between \(b_+\) and that boundary ray.

**Theorem 1 (I-Arc Convex-Hull Sweep).** *Let \(P\) be a counterclockwise
simple polygon in general position. As \(b\) sweeps counterclockwise from
\(b_-\) to \(b_+\) across \(\operatorname{int}(I)\), let
\(v_{b_-} = w_0, w_1, \dots, w_r = v_{b_+}\) (\(r \ge 0\)) be the distinct
exposed vertices visited on \(\partial\operatorname{conv}(P)\), with incoming
and outgoing polygon edges \(u_j, v_j\) at each \(w_j\).*

1. *(Boundary half-elimination.)* We have \(u_0 \notin J_0\) and
   \(v_r \notin J_0\). In particular, if \(r = 0\) (\(v_{b_-} = v_{b_+}\)),
   then neither incident edge at \(w_0\) belongs to \(J_0\), so \((u_0, v_0)\)
   is a protected core pair.
2. *(Non-supporting \(J_0\) forces an \(I\)-directed hull chord.)* For any fixed
   generic \(b \in \operatorname{int}(I)\), if the incoming edge \(u\) at
   \(v_b\) belongs to \(J_0\) and its line does not support \(P\), then the
   incoming convex hull chord \(e_L = [w_L, v_b]\) of \(\operatorname{conv}(P)\)
   has direction \(W_L = v_b - w_L\) strictly between \(u\) and \(b\), hence
   \(W_L \in \operatorname{int}(I)\). Symmetrically, if the outgoing edge
   \(v \in J_0\) at \(v_b\) is non-supporting, the outgoing hull chord
   \(e_R = [v_b, w_R]\) has direction \(W_R = w_R - v_b \in \operatorname{int}(I)\).
3. *(All-\(J_0\) \(I\)-arc dichotomy.)* Either:
   - **(a)** There exists \(j \in \{0, \dots, r-1\}\) such that the strictly
     supporting convex hull chord \([w_j, w_{j+1}]\) has **both** its first
     outgoing polygon step \(v_j\) and its last incoming polygon step
     \(u_{j+1}\) in \(J_0\); or
   - **(b)** There exists \(j \in \{0, \dots, r\}\) such that
     \(u_j, v_j \notin J_0\), so \((u_j, v_j)\) is a **protected core pair**
     with an empty tail gap between them and \(-T \subset \operatorname{cone}(u_j, v_j)\),
     exposed by some \(b \in \operatorname{int}(I)\).

*Furthermore, over a uniform cyclic order of \(s\), the probability of event
(a) (across both orientations) is at most*
\[
  \frac{(2 + 4 H_{n-2}) |J_0|}{n - 1} = O(n^{-1/2 - \alpha} \ln^2 n). \tag{2}
\]

*Proof.*
**Part 1.** At \(w_0 = v_{b_-}\), we have \(\det(b_-, u_0) < 0\), so the ray of
\(u_0\) lies strictly clockwise of \(b_-\) (within angle \(\pi\)). By choice
of \(b_-\), no ray of \(J_0\) lies strictly clockwise of \(b_-\) inside \(I\),
and no ray of \(J_0\) lies outside \(I\) by definition. Thus \(u_0 \notin J_0\).
Symmetrically, at \(w_r = v_{b_+}\) we have \(\det(b_+, v_r) > 0\), so \(v_r\)
lies strictly counterclockwise of \(b_+\) and hence \(v_r \notin J_0\). If
\(r = 0\), then \(w_0 = w_r\) has \(u_0, v_0 \notin J_0\); since
\(b_- \in \operatorname{int}(I)\) lies in the open positive cone of
\((u_0, v_0)\) and neither boundary ray meets \(I\), the connected interval
\(I\) lies entirely in \(\operatorname{cone}(u_0, v_0)\), making \((u_0, v_0)\)
a protected core pair (neither step can lie in \(T\) since \(-T \subset I\)).

**Part 2.** Suppose \(u \in J_0\) is incoming to \(v_b\) and does not support
\(P\). Then the predecessor \(w_L\) of \(v_b\) on
\(\partial\operatorname{conv}(P)\) is distinct from \(v_b - u\). Since \(v_b\)
is the unique minimum of \(y_b\), we have
\[
  \det(b, w_L - v_b) > 0 \implies \det(b, W_L) < 0,
\]
so \(W_L = v_b - w_L\) is strictly clockwise of \(b\). Since
\(e_L = [w_L, v_b]\) is a strictly supporting hull edge of \(P\) with \(P\) on
its left, the vertex \(v_b - u \notin \{w_L, v_b\}\) lies strictly to the left
of \(e_L\):
\[
  \det(W_L, (v_b - u) - v_b) > 0 \implies \det(W_L, u) < 0,
\]
so \(u\) is strictly clockwise of \(W_L\). Because \(u \in I\),
\(b \in \operatorname{int}(I)\), and \(I\) is a convex angular interval of
width less than \(\pi\), the ray \(W_L\) strictly between \(u\) and \(b\) must
lie in \(\operatorname{int}(I)\). The outgoing case is symmetric.

**Part 3.** Assume (b) fails, so for every \(j \in \{0, \dots, r\}\), at least
one of \(u_j, v_j\) lies in \(J_0\). Define bits \(A_j = \mathbf{1}_{u_j \in J_0}\)
and \(B_j = \mathbf{1}_{v_j \in J_0}\). By Part 1, \(A_0 = 0\) and \(B_r = 0\).
Since \(A_j \vee B_j = 1\) for every \(j\), we have \(B_0 = 1\) and
\(A_r = 1\), which forces \(r \ge 1\). Let
\[
  j^* = \min \{j \in \{1, \dots, r\} : A_j = 1\}.
\]
The set is nonempty because \(A_r = 1\). If \(j^* = 1\), then \(B_0 = 1\) and
\(A_1 = 1\). If \(j^* \ge 2\), minimality gives \(A_{j^* - 1} = 0\), so
\(A_{j^* - 1} \vee B_{j^* - 1} = 1\) forces \(B_{j^* - 1} = 1\) and
\(A_{j^*} = 1\). In all cases, setting \(j = j^* - 1 \in \{0, \dots, r-1\}\),
we obtain \(v_j \in J_0\) and \(u_{j+1} \in J_0\).

Finally, because \(w_j\) and \(w_{j+1}\) are consecutive vertices on
\(\partial\operatorname{conv}(P)\), the segment \([w_j, w_{j+1}]\) strictly
supports \(P\) on its left, and the forward time arc of \(P\) from \(w_j\) to
\(w_{j+1}\) starts with the outgoing edge \(v_j \in J_0\) at \(w_j\) and ends
with the incoming edge \(u_{j+1} \in J_0\) at \(w_{j+1}\). By the arbitrary-marking supporting-chord bound
([marked-maximum-gap-swap.md](2026-12-02-marked-maximum-gap-swap.md)), the
probability that a uniform cyclic order has any strictly supporting chord with
both endpoint steps in \(J_0\) is at most \((2 + 4H_{n-2})|J_0|/(n-1)\).
Combining with (1) gives (2). QED.

**Remark.** If we apply [exposed-corner-reduction.md](2026-12-02-exposed-corner-reduction.md)
at both fixed boundary tangents \(b_-\) and \(b_+\), then outside probability
\(O(n^{-1/2 - 1/2048})\) the only surviving \(J_0\)-blocked polygons satisfy
\(r \ge 2\), \(v_0 \in J_0\) (non-supporting), \(u_r \in J_0\)
(non-supporting), and have at least one intermediate protected core corner
\(w_j\) (\(1 \le j \le r-1\)).

---

## 3. Heavy-Core Threshold Optimization and Opposite-Gap Crossings

Condition on the unordered multiset \(\mathcal{W}\) of the \(k\) tagged tail
gap words in the \(k\) gaps of the core cycle \(C\). Recall from
[exposed-corner-reduction.md](2026-12-02-exposed-corner-reduction.md) that
outside probability \(O(n^{-2})\), the empty-word count satisfies
\(e = O(k^2/n + \ln n) = O(n^{2\alpha})\) and the random-gap hit sum satisfies
\(D \le 16\ln n\). For protected pairs \((i, j)\), the weight \(w_{ij}\) is the
fraction of words \(W \in \mathcal{W}\) with \(-W \in [0, s_i] + [0, s_j]\)
(including empties), and total weight \(M = \sum w_{ij} \le (D + e)\binom{k}{2}/k
\le \frac{1}{2}k(e + D) = O(k n^{2\alpha})\). Let \(w_{ij}^{\mathrm{ne}}
= w_{ij} - e/k\) for protected pairs (and \(0\) for non-protected pairs) be
the nonempty weight, and for each \(u \in C\) put
\(W_u = \sum_{j \ne u} w_{uj}\) and
\(W_u^{\mathrm{ne}} = \sum_{j \ne u} w_{uj}^{\mathrm{ne}}\).

For a threshold \(H > 0\), call \(u \in C\) **heavy** if \(W_u > H\), and let
\(H_{\mathrm{core}} = \{u \in C : W_u > H\}\).

**Theorem 2 (Heavy-Core Optimization and Opposite-Gap Bound).** *Let
\(\varepsilon \in (0, 1/2)\) and \(\alpha \in (0, \varepsilon / 384)\), and set
\(H = k^{1 - \varepsilon}\) in [exposed-corner-reduction.md](2026-12-02-exposed-corner-reduction.md).*

1. *(Light-light and heavy-supporting bounds.)* On the retained word multisets
   (\(e = O(n^{2\alpha})\), \(D \le 16\ln n\)), for any fixed generic
   \(b \in \operatorname{int}(I)\):
   - the conditional probability of a light-light protected corner at \(v_b\)
     is at most
     \[
       C \frac{e}{k} \frac{H^{1/32} M^{31/32}}{k - 1}
       = O\Big(\frac{e}{k} k^{-\varepsilon/32} (e + D)^{31/32}\Big)
       = O\big(n^{-1/2 - \varepsilon/64 + 3\alpha}\big)
       = O\big(n^{-1/2 - \varepsilon/128}\big); \tag{3}
     \]
   - the conditional probability of a heavy strictly supporting flank at
     \(v_b\) is at most
     \[
       \frac{8 e M}{k(k - 1) H} = O\big(n^{-1 + \varepsilon/2 + 4\alpha}\big);
       \tag{4}
     \]
   - the number of heavy core labels satisfies
     \[
       |H_{\mathrm{core}}| \le \frac{2M}{H}
       \le k^{\varepsilon} (e + D)
       = O\big(n^{\varepsilon/2 + 3\alpha}\big). \tag{5}
     \]
2. *(Arbitrarily small polynomial suppression suffices.)* For each
   \(u \in H_{\mathrm{core}}\), let \(E_u^{\mathrm{empty}}\) be the event
   that a specified neighboring gap of \(u\) (after \(u\) for incoming, before
   \(u\) for outgoing) is empty. Then
   \[
     \sum_{u \in H_{\mathrm{core}}} \Pr(E_u^{\mathrm{empty}} \mid \mathcal{W})
     = |H_{\mathrm{core}}| \cdot \frac{e}{k}
     = O\big(n^{-1/2 + \varepsilon/2 + 4\alpha}\big). \tag{6}
   \]
   Hence, if there exist constants \(C_0, \beta > 0\) such that for every
   retained \(\mathcal{W}\) and every \(u \in H_{\mathrm{core}}\),
   \[
     \Pr\big(\text{simple, } u \text{ non-supporting at } v_b \mid \mathcal{W}, E_u^{\mathrm{empty}}\big)
     \le C_0 k^{-\beta}, \tag{7}
   \]
   then choosing \(\varepsilon = \beta / 2\) and \(\alpha = \beta / 1000\)
   bounds both (3) and the non-supporting heavy-core contribution by
   \(O(n^{-1/2 - \beta / 256})\).
3. *(Opposite-gap direct crossing bound.)* For every \(u \in H_{\mathrm{core}}\)
   and large \(n\), we have \(W_u^{\mathrm{ne}} > H - e \ge H/2\). Moreover,
   conditional on \(\mathcal{W}\) and \(E_u^{\mathrm{empty}}\),
   \[
     \Pr\big(\text{simple} \mid \mathcal{W}, E_u^{\mathrm{empty}}\big)
     \le 1 - \frac{k}{(k - 1)^2} W_u^{\mathrm{ne}}. \tag{8}
   \]
   In particular, near-saturated hubs with
   \(W_u^{\mathrm{ne}} \ge (1 - k^{-\beta})(k - 1)\) satisfy (7) immediately.

*Proof.*
**Part 1.** Substituting \(M \le \frac{1}{2}k(e + D)\) and
\(H = k^{1 - \varepsilon}\) into equations (1) and (2) of
[exposed-corner-reduction.md](2026-12-02-exposed-corner-reduction.md) yields:
\[
  \frac{H^{1/32} M^{31/32}}{k - 1}
  = O\Big(k^{(1-\varepsilon)/32 - 1} \cdot k^{31/32} (e + D)^{31/32}\Big)
  = O\big(k^{-\varepsilon/32} (e + D)^{31/32}\big).
\]
Since \(k \asymp n^{1/2 + \alpha}\) and \(e, e + D = O(n^{2\alpha})\), we
have \(e/k = O(n^{-1/2 + \alpha})\),
\(k^{-\varepsilon/32} = O(n^{-\varepsilon(1/2 + \alpha)/32}) \le O(n^{-\varepsilon/64})\),
and \((e + D)^{31/32} = O(n^{(62/32)\alpha}) \le O(n^{2\alpha})\). Multiplying
gives \(O(n^{-1/2 - \varepsilon/64 + 3\alpha})\). Since \(\alpha < \varepsilon / 384\),
we have \(3\alpha < \varepsilon / 128\), proving (3). Similarly,
\[
  |H_{\mathrm{core}}| \le \frac{2M}{H} \le \frac{k(e + D)}{k^{1 - \varepsilon}}
  = k^{\varepsilon}(e + D)
  = O\big(n^{\varepsilon(1/2 + \alpha) + 2\alpha}\big)
  = O\big(n^{\varepsilon/2 + 3\alpha}\big),
\]
using \(\varepsilon \alpha < \alpha\), which proves (5). Multiplying (5) by
\(O(e / (k(k-1))) = O(n^{-1})\) proves (4).

**Part 2.** Conditional on \(\mathcal{W}\), the assignment of the \(k\) words
to the \(k\) core gaps is uniform and independent of the core cycle, so
\(\Pr(E_u^{\mathrm{empty}} \mid \mathcal{W}) = e/k\) for each fixed
\(u \in H_{\mathrm{core}}\). Summing over \(u \in H_{\mathrm{core}}\) gives
(6). Under (7), the non-supporting heavy-core contribution is at most
\[
  O\big(n^{-1/2 + \varepsilon/2 + 4\alpha}\big) \cdot C_0 k^{-\beta}
  = O\big(n^{-1/2 + \varepsilon/2 + 4\alpha - \beta/2}\big).
\]
Setting \(\varepsilon = \beta / 2\) and \(\alpha = \beta / 1000\) makes the
exponent in (3) at most \(-1/2 - \beta/128 + 3\beta/1000 < -1/2 - \beta/256\)
and the heavy-core exponent at most \(-1/2 - \beta/4 + 4\beta/1000 < -1/2 - \beta/5\).

**Part 3.** Since \(u\) has at most \(k - 1\) neighbors in \(C\), empty words
contribute at most \((k - 1)(e/k) < e\) to \(W_u\), so
\(W_u^{\mathrm{ne}} > H - e\). For \(\varepsilon < 1/2\) and
\(\alpha < \varepsilon/256\), \(e = O(n^{2\alpha}) = o(k^{1-\varepsilon})\),
giving \(W_u^{\mathrm{ne}} \ge H/2\) for large \(n\).

Suppose \(E_u^{\mathrm{empty}}\) fixes the gap immediately **after** \(u\) to
be empty (the case before \(u\) is symmetric). Look at the gap immediately
**before** \(u\). Conditional on \(\mathcal{W}\) and \(E_u^{\mathrm{empty}}\),
the core label \(j \in C \setminus \{u\}\) immediately preceding \(u\) is
uniform over \(C \setminus \{u\}\), and independently the word \(W\) in the
gap between \(j\) and \(u\) is uniform over the remaining \(k - 1\) words of
\(\mathcal{W}\) (which include all nonempty words of \(\mathcal{W}\)). For a
fixed \(j \ne u\), the number of nonempty words \(W \in \mathcal{W}\) with
\(-W \in [0, s_j] + [0, s_u]\) is \(k w_{uj}^{\mathrm{ne}}\). In general
position any such word satisfies \(-W = \lambda s_j + \mu s_u\) with
\(0 < \lambda, \mu < 1\), so with origin at the end of \(s_j\), the point
\(-\lambda s_j = W + \mu s_u\) is a proper crossing between the edges \(s_j\)
and \(s_u\) (just as in [contracting-random-gaps.md](2026-12-02-contracting-random-gaps.md)).
Averaging over \(j \in C \setminus \{u\}\) gives crossing probability
\(\frac{1}{k-1} \sum_{j \ne u} \frac{k w_{uj}^{\mathrm{ne}}}{k-1}
= \frac{k}{(k-1)^2} W_u^{\mathrm{ne}}\), proving (8). QED.

---

## 4. Sharp Omega(n^{-1/2}) Local-Crossing Obstruction at a Fixed Tangent

The following construction shows that testing only the exposed-vertex geometry
at \(v_b\) together with absence of crossings against the non-supporting edge
\(u\) itself cannot beat \(\Omega(n^{-1/2})\), even for a **single** fixed
label \(u \in J_0\) at critical Tukey depth \(d \asymp \sqrt{n}\) and low
triple count \(B = O(n^2)\).

**Theorem 3 (Fixed-Tangent Non-Supporting Hub Obstruction).** *Fix
\(\alpha \in (0, 1/8)\). For every sufficiently large \(n\), there exists a
general-position closed list \(s\) of length \(n\) with:*
- *exact Tukey depth \(d \ge \lfloor \sqrt{n}/4 \rfloor\);*
- *origin-enclosing triple count \(B = O(n^2)\);*
- *under the \(t\)-cut \(t = \lceil n^{1/2+\alpha} \rceil\) of Section 1, the
  direction \(b = (1, 0)\) lies in \(\operatorname{int}(I)\) and a fixed
  label \(u \in J_0\) satisfies the following event with probability at least
  \(c / \sqrt{n}\) (where \(c > 0\) is an absolute constant):*
  1. *\(v_b\) is the unique global minimum of \(y(p) = \det(b, p) = p_y\);*
  2. *\(u\) is the incoming edge at \(v_b\), and \((u, v)\) strictly cones over
     \(b\) (where \(v\) is the outgoing edge at \(v_b\));*
  3. *\(u\)'s line does **not** support the polygon (vertices lie strictly on
     both sides of \(\ell_u\));*
  4. ***no** edge of the polygon intersects the edge \(u\) except at its two
     endpoints.*

*Proof.* Put \(k_1 = \lfloor \sqrt{n}/4 \rfloor\),
\(t = \lceil n^{1/2 + \alpha} \rceil\), and \(m = n - 2k_1 - 3\). For large
\(n\), \(m = n - O(\sqrt{n}) > 4t\). Set
\[
  \tau = \frac{1}{100 k_1}, \qquad \eta = \frac{10^{-6}\tau}{m t}, \qquad
  \delta = \frac{1}{10^7 k_1^4}.
\]
Notice that \(2t \cdot 0.12\eta + k_1 \delta < \frac{0.002 \tau}{m} < \frac{0.01 \tau}{m}\) for all sufficiently
large \(n\). Define the unperturbed closed list \(s^{(0)}\) of \(n\) steps:
- \(u = (1, -0.05)\) (1 step, slope \(-0.05\), angle \(\approx -2.86^\circ\));
- \(u_1 = (-40, 0.1)\) (1 step);
- \(C^+\): \(k_1\) steps equal to \((10/k_1, 1/k_1)\) (sum \((10, 1)\), angle
  \(\approx 5.71^\circ\));
- \(C^-\): \(k_1\) steps equal to \((\delta, -\delta)\) (angle \(315^\circ\));
- \(T_1\): \(m_1 = m - 2t\) steps equal to \((-\tau/m, 0.07\tau/m)\) (angle
  \(\approx 176.0^\circ\));
- \(T_2\): \(m_2 = 2t\) steps equal to \((-\eta, -0.07\eta)\) (angle
  \(\approx 184.0^\circ\));
- \(u_2 = -\big(u + u_1 + \sum C^+ + \sum C^- + \sum T_1 + \sum T_2\big)
  = (29 + O(k_1^{-1}), -1.05 + O(k_1^{-1}))\) (1 step, slope \(\approx -0.0362\)).

**Depth, triple count, and \(t\)-cut.** The three groups \(C^+\)
(\(5.71^\circ\)), \(T_1\) (\(176.0^\circ\)), and \(C^-\) (\(315^\circ\))
have pairwise angular gaps \(170.3^\circ\), \(139.0^\circ\), and \(50.7^\circ\),
all strictly less than \(180^\circ\), so they strictly positively span
\(\mathbb{R}^2\). Every open half-plane contains at least one of these three
groups, giving \(d \ge \min(k_1, m_1, k_1) = k_1 = \lfloor \sqrt{n}/4 \rfloor\).
The \(m\) negative-\(x\) steps in \(T_1 \cup T_2\) occupy \([176^\circ, 184^\circ]\),
with \(m_2 = 2t\) steps at \(184^\circ\) and \(m_1 = m - 2t\) steps at
\(176^\circ\). Discarding the lowest \(t\) and highest \(t\) negative-\(x\)
slopes (the only other negative-\(x\) step is \(u_1\) at \(179.86^\circ\)) still
leaves \(t\) steps of \(T_2\) and \(m - 3t\) steps of \(T_1\) in the tail \(T\).
Thus \(I = -I_{\mathrm{tail}} = [-4.0^\circ, +4.0^\circ]\),
\(b = (1, 0) \in \operatorname{int}(I)\), and \(u = (1, -0.05) \in J_0\).
Any origin-enclosing triple either uses at least two steps outside
\(T_1 \cup T_2\) (at most \(\binom{2k_1 + 3}{2} n = O(n^2)\) triples), or uses
one step of \(J_0 = \{u, u_2\}\), one of \(T_1\), and one of \(T_2\) (at most
\(2 m_1 m_2 = O(t n) = O(n^{3/2 + \alpha}) = o(n^2)\) triples). Thus
\(B = O(n^2)\).

**The event and deterministic geometry.** Root the uniform cyclic order at
\(u\), leaving a uniform linear order of the remaining \(n - 1\) steps forming
an open chain \(Q\) from \(v_b = (0, 0)\) to \(-u = (-1, 0.05)\). Consider the
event \(\mathcal{E}\) that:
- both the first step \(v\) and the last step \(v_{\mathrm{last}}\) of \(Q\)
  belong to \(T_1\) (probability
  \(m_1(m_1 - 1) / [(n - 1)(n - 2)] = 1 - o(1)\));
- in the relative order of \(C^+ \cup \{u_1, u_2\}\), \(u_1\) follows at least
  \(\lceil 0.3 k_1 \rceil\) and at most \(\lfloor 0.7 k_1 \rfloor\) steps of
  \(C^+\), and \(u_2\) follows **all** \(k_1\) steps of \(C^+\).

Since \((v, v_{\mathrm{last}}) \in T_1^2\) is independent of the relative
order of \(C^+ \cup \{u_1, u_2\}\), we have
\[
  \Pr(\mathcal{E})
  = \frac{m_1(m_1 - 1)}{(n - 1)(n - 2)} \cdot
    \frac{\lfloor 0.7 k_1 \rfloor - \lceil 0.3 k_1 \rceil + 1}{(k_1 + 2)(k_1 + 1)}
  = \frac{0.4 - o(1)}{k_1} \ge \frac{1.5}{\sqrt{n}}
\]
for all sufficiently large \(n\). On \(\mathcal{E}\), we check properties 1--4
deterministically for \(s^{(0)}\) (with strict inequalities):

1. *Unique minimum of \(y\):* The first step \(v \in T_1\) raises \(y\) from
   \(0\) to \(0.07\tau / m\). Before \(u_2\), the total negative \(y\)-drop
   from all of \(T_2 \cup C^-\) is at most
   \(2t \cdot 0.07\eta + k_1 \delta < 0.01\tau / m\), so every vertex before
   \(u_2\) has \(y > 0.06\tau / m > 0\). At \(u_2\), all \(k_1\) steps of
   \(C^+\) and \(u_1\) have already occurred, so \(y\) right before \(u_2\) is
   at least \(1 + 0.1 - 0.01\tau/m > 1.099\), and \(u_2\) drops \(y\) by at
   most \(1.05 + O(k_1^{-1})\), leaving \(y > 0.04 > 0\) at and after \(u_2\).
2. *Cone condition at \(v_b\):* We have \(u_y = -0.05 < 0 < v_y = 0.07\tau/m\)
   and \(\det(u, v) = (1)(0.07\tau/m) - (-0.05)(-\tau/m) = 0.02\tau/m > 0\),
   so \((u, v)\) strictly cones over \(b = (1, 0)\).
3. *Non-support of \(u\):* Write \(\phi(x, y) = \det(u, (x, y)) = y + 0.05 x\),
   so \(\ell_u = \{\phi = 0\}\), with \(u\) connecting \((-1, 0.05)\) to
   \((0, 0)\). Immediately after \(u_1\), at most \(0.7 k_1\) steps of \(C^+\)
   have occurred, so \(x \le 7 - 40 + O(k_1^{-1}) < -32\) and \(y \le 0.81\),
   giving \(\phi(x, y) < 0.81 - 1.6 = -0.79 < 0\). Meanwhile \(\phi(v) > 0\).
   Thus vertices lie strictly on both sides of \(\ell_u\).
4. *Zero crossings with \(u\):*
   - Before \(u_1\): every step of \(T_1\) increases \(\phi\) by
     \(0.02\tau/m\), every step of \(C^+\) increases \(\phi\) by
     \(1.5/k_1\), and all of \(T_2 \cup C^-\) combined decrease \(\phi\) by at
     most \(2t(0.12\eta) + k_1(0.95\delta) < 0.01\tau/m\). Since
     \(\phi(v) = 0.02\tau/m\), every vertex after \((0, 0)\) and before \(u_1\)
     satisfies \(\phi > 0.01\tau/m > 0\).
   - Across \(u_1\): before \(u_1\), at least \(0.3 k_1\) steps of \(C^+\) have
     occurred, so \(y > 0.3 - 0.01\tau/m > 0.29\), and \(u_1\) raises \(y\) by
     \(+0.1\), so the entire segment \(u_1\) lies strictly in \(y > 0.29 > 0.05\)
     and cannot meet \(u \subset \{0 \le y \le 0.05\}\).
   - Between \(u_1\) and \(u_2\): \(x \le 10 - 40 + O(k_1^{-1}) < -29\) and
     \(y \le 1.11\), so \(\phi < 1.11 - 1.45 = -0.34 < 0\).
   - Across \(u_2\) and after \(u_2\): tracing backward from \((-1, 0.05)\),
     the last step \(v_{\mathrm{last}} \in T_1\) starts at
     \((-1 + \tau/m, 0.05 - 0.07\tau/m)\), where \(\phi = -0.02\tau/m < 0\).
     Every remaining step after \(u_2\) belongs to \(T_1 \cup T_2 \cup C^-\);
     going backward, each \(T_1\) step changes \(\phi\) by \(-0.02\tau/m\),
     while all of \(T_2 \cup C^-\) combined increase \(\phi\) by at most
     \(2t(0.12\eta) + k_1(0.95\delta) < 0.01\tau/m\). Hence every vertex from
     the endpoint of \(u_2\) up to the start of \(v_{\mathrm{last}}\)
     satisfies \(\phi < -0.01\tau/m < 0\). Since the start of \(u_2\) also has
     \(\phi < -0.34 < 0\), the entire edge \(u_2\) and every edge after
     \(u_2\) before \(v_{\mathrm{last}}\) lie strictly inside \(\{\phi < 0\}\),
     while \(v_{\mathrm{last}}\) meets \(u\) only at the shared endpoint
     \((-1, 0.05)\).

All finitely many strict inequalities in the depth, triple-count, \(t\)-cut,
and properties 1--4 persist under a sufficiently small generic closed
perturbation of \(s^{(0)}\) into general position. QED.

---

## 5. Open Bottleneck for Breaking 1/sqrt(n) Unconditionally

Combining [exposed-corner-reduction.md](2026-12-02-exposed-corner-reduction.md)
with Theorems 1 and 2 reduces proving \(p^*(n) \le C n^{-1/2 - \delta}\) to
two clean, self-contained open lemmas:

1. **2D Half-Space Persistence (closes \(J_0\) completely via Theorem 1):**
   In Theorem 1(b), the protected core corner \(w_j\) on the \(I\)-arc is
   exposed by an unknown \(b \in \operatorname{int}(I)\). Writing
   \(b = \alpha b_- + \beta b_+\) (\(\alpha, \beta \ge 0\)), the mirrored
   2D walk \(S_m = \sum_{t=1}^m (\sigma_t c_t + \tau_t w_t)\) (with independent
   fair signs \(\sigma_t, \tau_t \in \{\pm 1\}\) and uniform layer order) must
   satisfy \(\exists \theta \in [0, 1]\) such that
   \(\theta X_m + (1 - \theta) Y_m \le 2\) for all \(m = 1, \dots, r\), where
   \(X_m = \det(b_-, S_m) / a_{uv}(b_-)\) and
   \(Y_m = \det(b_+, S_m) / a_{uv}(b_+)\). Numerical experiments confirm a
   power decay \(O(z^{-\gamma})\) even with exponentially multiscale opposite-sign
   word perturbations \(w_t = (2^t, -2^t)\), but proving a 2D analog of the
   cycle-decomposition persistence bound of
   [sparse-seams-at-an-extremum.md](2026-12-02-sparse-seams-at-an-extremum.md)
   remains open.
2. **Conditional Block-RWD Suppression (closes \(H_{\mathrm{core}}\) completely
   via Theorem 2):** Prove that for any general-position closed list, any
   retained unordered word multiset \(\mathcal{W}\) (with \(e = O(n^{2\alpha})\)
   and \(D \le 16\ln n\)), and any fixed heavy label \(u \in H_{\mathrm{core}}\),
   \(\Pr(\text{simple, } u \text{ non-supporting at } v_b \mid \mathcal{W}, E_u^{\mathrm{empty}})
   \le C_0 k^{-\beta}\) for some absolute constant \(\beta > 0\). By Theorem 3,
   this cannot be proved by testing crossings against \(u\) alone; it must use
   global simplicity of the remaining \(k - 1\) randomly paired blocks
   \((c_i, W_{\pi(i)})\).
