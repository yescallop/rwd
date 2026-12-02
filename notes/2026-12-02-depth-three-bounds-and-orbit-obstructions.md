Status: PROVED-INFORMAL (Gemini 4 Neon). Elementary all-n bound at closed Tukey depth 3 and exact all-n downward-orbit / Cayley-ball obstructions, pending Lean formalization.

# Depth-three chord bounds and downward-orbit obstructions

This note records two complementary results at closed Tukey depth \(d = 3\) for the Randomly Walked Dog conjecture (\(p(s) \le 2/(n-1)\)):

* **Improved all-\(n\) depth-\(3\) upper bound (`PROVED-INFORMAL`):** Separating the canonical hull-carrying chord of [2026-12-02-marked-maximum-gap-swap.md](2026-12-02-marked-maximum-gap-swap.md) by exact mark count \(u \in \{1, 2, 3\}\) and bounding a \(1\)-positive-step complementary arc by the largest mark width \(x_{\max}\) lowers the all-\(n\) depth-\(3\) bound from the trunk's \(2\cdot 3(3 + \ln 6)/(n-1) \approx 28.7506/(n-1)\) (`Rwd.LowDepth`) to
  \[
    p(s) \le \frac{12 + 4\ln 3}{n - 1} < \frac{16.3945}{n - 1}
    \qquad (n \ge 4),
  \]
  with zero asymptotic error terms. The same Vandermonde \(u\)-decomposition also sharpens the trunk constants at \(d = 4\) and \(d = 5\).
* **All-\(n\) downward-orbit and Cayley-ball obstruction (`OBSTRUCTION`):** An explicit integer family \(s_9^{(r)} \in \mathcal{A}_{r+8}\) (\(n = r + 8 \ge 9\)) of **exact** closed Tukey depth \(3\) with a **unique** depth-\(3\) marking achieves a single downward-orbit simple fraction of at least \(3(r+1)(r+2)/[(r+5)(r+6)(r+7)] = 3/(n-1) - O(n^{-2}) > 2/(n-1)\). The same asymptotic \(3/2\) excess persists under averaging over any fixed-radius ball in the adjacent-transposition Cayley graph of \(S_m/C_m\) and under small general-position perturbations.

All proofs use only elementary coordinate, affine, and finite-combinatorial arguments (no Jordan Curve Theorem).

---

## 1. Exact mark-count bound at closed Tukey depth \(3\) (`PROVED-INFORMAL`)

**Theorem 1.** *For every integer \(n \ge 4\) and every closed step list \(s \in \mathcal{A}_n\) of closed Tukey depth at most \(3\),*
\[
  p(s) \le \frac{12 + 4\ln 3}{n - 1} < \frac{16.3945}{n - 1}.
  \tag{1}
\]

**Lemma 1 (1-positive-step range).** *Let \(w_0, w_1, \dots, w_j \in \mathbb{R}\) be the partial sums of \(j \ge 1\) real increments containing at most one positive increment \(A \ge 0\) and negative increments whose absolute values sum to \(B \ge 0\). Then \(\max_t w_t - \min_t w_t \le \max(A, B)\).*

*Proof.* If there is no positive increment, \(w_t\) decreases from \(w_0\) to \(w_0 - B\), giving range \(B\). Otherwise let \(r \in \{0, \dots, j - 1\}\) be the unique index with \(w_{r+1} - w_r = A\), and set \(B_1 := w_0 - w_r \ge 0\) and \(B_2 := w_{r+1} - w_j \ge 0\), so \(B_1 + B_2 = B\). Monotonicity on \(\{0, \dots, r\}\) and \(\{r + 1, \dots, j\}\) gives \(\max_t w_t = \max(w_0, w_{r+1})\) and \(\min_t w_t = \min(w_r, w_j)\). All four pairwise differences \(w_0 - w_r = B_1\), \(w_0 - w_j = B - A\), \(w_{r+1} - w_r = A\), and \(w_{r+1} - w_j = B_2\) are at most \(\max(A, B)\). \(\square\)

**Lemma 2 (Exact finite-sum inequality).** *For every integer \(m \ge 1\) and every \(\theta \in (0, 1]\),*
\[
  \Phi_m(\theta)
  := \frac{1}{m + 1}\sum_{j=1}^{m} (m + 1 - j)\min\!\left(\frac{1}{j},\; \frac{1}{\theta m}\right)
  \le \ln\!\left(\frac{1}{\theta}\right) + \frac{\theta}{2}
  =: \Psi(\theta).
  \tag{2}
\]

*Proof.* Both \(\Phi_m\) and \(\Psi\) are continuous on \((0, 1]\), and \(\Phi_m(1) = \frac{1}{m+1}\sum_{j=1}^{m} \frac{m+1-j}{m} = \frac{1}{2} = \Psi(1)\). On each open interval \(\theta \in \bigl(\frac{L}{m}, \frac{L+1}{m}\bigr)\) with \(L \in \{0, \dots, m - 1\}\), put \(x := \theta m \in (L, L + 1) \subset (0, m)\). Differentiating termwise gives
\[
  \Phi_m'(\theta) = -\frac{L(2m + 1 - L)}{2 m(m + 1)\theta^2},
  \qquad
  \Psi'(\theta) = -\frac{2 - \theta}{2\theta}
  = -\frac{\frac{m+1}{m}\,x(2m - x)}{2 m(m + 1)\theta^2}.
\]
Because \(t \mapsto t(2m - t)\) is strictly increasing on \([0, m]\) and \(0 \le L < x < m\),
\[
  \frac{m + 1}{m}\,x(2m - x)
  > \frac{m + 1}{m}\,L(2m - L)
  = L(2m + 1 - L) + \frac{L(m - L)}{m}
  \ge L(2m + 1 - L).
\]
Hence \(\Phi_m'(\theta) > \Psi'(\theta)\) on every open subinterval, so \(\Phi_m(\theta) \le \Psi(\theta)\) on \((0, 1]\). \(\square\)

*Proof of Theorem 1.* If \(s\) has closed Tukey depth \(\le 2\), `Rwd.DepthTwo` gives \(p(s) \le 2/(n-1)\). Otherwise apply the trunk's general-position perturbation preserving all simple orderings and keeping at most \(3\) positive horizontal steps (`Rwd.LowDepth`, Proposition 5.5). Choose coordinates (tilting the horizontal functional slightly if needed so the three positive steps have distinct \(x\)-coordinates while keeping all \(n\) signs unchanged) with \(3\) marked steps \(M = \{u_1, u_2, u_3\}\) having \(x(u_i) > 0\) summing to \(T > 0\), and \(m := n - 3 \ge 1\) negative steps \(D = [n] \setminus M\) having \(x(d_j) < 0\) and \(\sum_{j \in D} |x(d_j)| = T\). Let \(u_* \in M\) be the unique mark attaining \(x_{\max} := \max_{i \in M} x(u_i) = \theta T\), so \(\theta \in [\tfrac{1}{3}, 1]\).

By the hull-carrying arc lemma ([2026-12-02-marked-maximum-gap-swap.md](2026-12-02-marked-maximum-gap-swap.md) §4), every simple oriented cyclic ordering admits a directed supporting chord \(PQ\) (forward arc \(S \subsetneq [n]\) of length \(k = |S|\), complement \(S^c\) of length \(j = n - k\)) with both ends of \(S\) in \(M\), all other vertices strictly on the odd side of \(PQ\), and all convex-hull vertices on \(S^c\) (so \(S^c\) has horizontal range \(\ge \theta T\)). Partition simple orderings into \(E_1, E_2, E_3\) according to \(u := |S \cap M| \in \{1, 2, 3\}\):

1. **\(E_1\) (\(u = 1\), hence \(k = 1\)):** Three marks times two supporting sides, each costing at most \(1/(n - 1)\) by normal projection, give \(\mathbb{P}(E_1) \le \frac{6}{n - 1}\).
2. **\(E_2\) (\(u = 2\), \(2 \le k \le n - 1\)):** Fix the omitted mark \(u_c \in M\) (\(3\) choices), starting time (\(n\) choices), supporting side (\(2\) choices), and \(j = n - k \in \{1, \dots, m + 1\}\). A uniform \(k\)-subset has \(S \cap M = M \setminus \{u_c\}\) with probability \(\binom{m}{k-2}/\binom{n}{k} = \frac{k(k-1)j}{n(n-1)(m+1)}\). Conditional on \(S\), the sharp \(1\)D marked-maximum bound with \(u = 2\) costs at most \(\frac{1}{k(k-1)}\) for \(S\), and \(S^c\) independently costs at most \(\frac{1}{j}\).
   - For \(u_c = u_*\) (\(1\) mark), summing over \(j = 1, \dots, m + 1\) contributes at most \(\frac{2}{n - 1}\).
   - For each of the two marks \(u_c \ne u_*\), \(x(u_c) < \theta T\), so Lemma 1 forces \(B(S^c) := \sum_{i \in S^c \setminus \{u_c\}} |x_i| \ge \theta T\). Since \(S^c \setminus \{u_c\}\) is a uniform \((j - 1)\)-subset of \(D\), Markov's inequality yields \(\mathbb{P}(B(S^c) \ge \theta T \mid S \cap M = M \setminus \{u_c\}) \le \min(1, \frac{j-1}{\theta m})\). Setting \(L := \lfloor \theta m \rfloor\) and \(f := \theta m - L \in [0, 1)\),
     \[
       \sum_{r=0}^{m} \min\!\left(1, \frac{r}{\theta m}\right)
       = \frac{L(L + 1)}{2\theta m} + m - L
       = m\!\left(1 - \frac{\theta}{2}\right) + \frac{1}{2} - \frac{f(1 - f)}{2\theta m}
       \le (m + 1)\!\left(1 - \frac{\theta}{2}\right),
     \]
     using \(f(1 - f) \ge 0\) and \(\frac{1}{2} \le 1 - \frac{\theta}{2}\). Summing over both marks \(u_c \ne u_*\) gives \(\mathbb{P}(E_2) \le \frac{2 + 4(1 - \theta/2)}{n - 1} = \frac{6 - 2\theta}{n - 1}\).
3. **\(E_3\) (\(u = 3\), \(3 \le k \le n - 1\)):** Here \(j = n - k \in \{1, \dots, m\}\), \(\mathbb{P}(M \subset S) = \frac{k(k-1)(m+1-j)}{n(n-1)(m+1)}\), the first arc costs at most \(\frac{2}{k(k-1)}\), the zero-mark complement \(S^c \subset D\) costs at most \(\frac{1}{j}\), and Lemma 1 + Markov give \(\mathbb{P}(\sum_{i \in S^c} |x_i| \ge \theta T \mid M \subset S) \le \min(1, \frac{j}{\theta m})\). Summing over \(n\) roots, \(2\) sides, and \(j = 1, \dots, m\) yields \(\mathbb{P}(E_3) \le \frac{4}{n - 1}\Phi_m(\theta) \le \frac{4}{n - 1}\bigl(\ln(1/\theta) + \theta/2\bigr)\) by Lemma 2.

Adding all three bounds, the \(\pm 2\theta\) terms cancel identically:
\[
  p(s) \le \frac{6 + (6 - 2\theta) + 4(\ln(1/\theta) + \theta/2)}{n - 1}
  = \frac{12 + 4\ln(1/\theta)}{n - 1}
  \le \frac{12 + 4\ln 3}{n - 1}.
  \qquad \square
\]

*Remark (Fixed depth \(d \ge 3\)).* For general \(d \ge 3\), Vandermonde's identity evaluates the exact \(2 \le u \le d - 1\) sum without Markov to \(\frac{4(d-1)H_{d-1} - 2d}{n - 1}\), giving \(p(s) \le \frac{2(d-1)(2H_{d-1} + 1 + \ln d)}{n - 1}\), which also improves the trunk bound at \(d = 4\) (\(36.32/(n-1)\) vs \(43.88/(n-1)\)) and \(d = 5\) (\(54.21/(n-1)\) vs \(59.96/(n-1)\)).

---

## 2. Exact depth-\(3\) downward-orbit and Cayley-ball obstruction (`OBSTRUCTION`)

**Theorem 2.** *For every integer \(r \ge 1\), set \(n = r + 8 \ge 9\) (\(m = r + 5\) downward steps) and define \(s_9^{(r)} \in \mathcal{A}_{r+8}\) from*
\[
  s_9 = \bigl(\underbrace{(12,13)}_{u_0},\; \underbrace{(13,-4)}_{d_0},\; \underbrace{(-1,16)}_{u_1},\; \underbrace{(-9,19)}_{u_2},\; \underbrace{(-11,-1)}_{d_1},\; \underbrace{(-14,-4)}_{d_2},\; \underbrace{(-2,-11)}_{d_3},\; \underbrace{(2,-17)}_{d_4},\; \underbrace{(10,-11)}_{d_5}\bigr)
\]
*by scaling the \(8\) steps other than \(d_0\) by \(r\) and replacing \(d_0\) by \(r\) copies \(d_0^{(1)} = \dots = d_0^{(r)} = (13, -4)\). Then:*

1. *\(s_9^{(r)}\) has exact closed Tukey depth \(3\) and a **unique** depth-\(3\) marking \(M = \{u_0, u_1, u_2\}\) (certified by \(\ell(x, y) = y\)).*
2. *The downward cyclic order \(\tau_r = (d_0^{(1)}, \dots, d_0^{(r)}, d_1, d_2, d_3, d_4, d_5)\) has at least \(6\binom{r+2}{2} = 3(r+1)(r+2)\) simple oriented walks out of \((r+5)(r+6)(r+7)\), giving*
   \[
     p_{\text{orbit}}(\tau_r)
     \ge \frac{3(r + 1)(r + 2)}{(r + 5)(r + 6)(r + 7)}
     = \frac{3}{n - 1} - O\!\left(\frac{1}{n^2}\right)
     > \frac{2}{n - 1}
   \]
   *(exact enumeration gives \(3r^2 + 27r + 63\) for \(r = 1, 2, 3, 4\): \(93/336, 129/504, 171/720, 219/990\)).*
3. *For every fixed radius \(k \ge 1\) in the adjacent-transposition Cayley graph of \(S_m / C_m\), the average of \(p_{\text{orbit}}(\tau)\) over the radius-\(k\) ball around \(\tau_r\) is at least \(\frac{3}{n - 1} - O_k(n^{-2}) > \frac{2}{n - 1}\) for all sufficiently large \(n\).*
4. *All properties (1)–(3) persist under sufficiently small closed general-position perturbations.*

*Proof.* Scale all coordinates by \(1/r\), so \(u_0, u_1, u_2, d_1, \dots, d_5\) retain their \(s_9\) coordinates and each \(d_0^{(i)} = d_0 / r\).

1. Direct evaluation of the \(9\) ray normals of \(s_9\) confirms general position, exact closed Tukey depth \(3\), and uniqueness of the depth-\(3\) marking \(M = \{u_0, u_1, u_2\}\) (\(\ell(x, y) = y\) is strictly positive on \(M\) and strictly negative on \(d_0, \dots, d_5\)). Replacing \(d_0\) by \(r\) positive multiples of \(d_0\) can only preserve or increase counts in half-planes containing \(d_0\) while keeping \(\#\{j : y_j > 0\} = 3\).
2. For each of the \(6\) permutations \((u_a, u_b, u_c)\) of \(M\) and each \(0 \le p \le q \le r\), form the cyclic walk
   \[
     \pi(u_a, u_b, u_c; p, q)
     = \bigl(\underbrace{d_0^{(1)}, \dots, d_0^{(p)}}_{p},\; u_a,\; \underbrace{d_0^{(p+1)}, \dots, d_0^{(q)}}_{q-p},\; u_b,\; \underbrace{d_0^{(q+1)}, \dots, d_0^{(r)}}_{r-q},\; u_c,\; d_1, d_2, d_3, d_4, d_5\bigr).
   \]
   All \(6\binom{r+2}{2} = 3(r+1)(r+2)\) walks are distinct oriented cyclic orders in the orbit of \(\tau_r\) (\(u_c\) is uniquely identified as the step immediately preceding \(d_1\)). Split each walk at \(O = (0, 0)\) and \(Q := d_0 + u_0 + u_1 + u_2 = (15, 44)\):
   - **Staircase from \(O\) to \(Q\):** Set \(L(x) := d_0 \wedge x = 13y + 4x\). Then \(L(d_0) = 0\) and \(L(u_0) = 217\), \(L(u_1) = 204\), \(L(u_2) = 211\) (all \(> 0\)), while \(d_0 \cdot d_0 = 185 > 0\). Hence the staircase is strictly monotone in \(L\) across \(u_a, u_b, u_c\) and non-backtracking along \(d_0/r\), so it is simple. Moreover, every point before \(u_c\) uses at most two marks and a fraction \(t \in [0, 1]\) of \(d_0\), while \(u_c\) joins \(Q - u_c = d_0 + u_a + u_b\) to \(Q\). Thus the entire staircase lies in the fixed \(15\)-vertex polytope
     \[
       P_{\text{stair}} := \operatorname{conv}\!\Bigl(\{Q\} \cup \bigl\{\epsilon d_0 + \sum_{i \in A} u_i : \epsilon \in \{0, 1\},\; A \subsetneq M\bigr\}\Bigr).
     \]
   - **Exterior chain from \(Q\) to \(O\):** The vertices of \((d_1, \dots, d_5)\) are \((15,44) \to (4,43) \to (-10,39) \to (-12,28) \to (-10,11) \to (0,0)\), with consecutive determinants \(d_1 \wedge d_2 = 30\), \(d_2 \wedge d_3 = 146\), \(d_3 \wedge d_4 = 56\), \(d_4 \wedge d_5 = 148\) (all \(> 0\)), so the exterior chain is strictly convex and simple.
   - **Separation and non-backtracking:** Evaluating \((B - A) \wedge (P - A)\) over all \(15\) vertices \(P\) of \(P_{\text{stair}}\) for each exterior edge \(A \to B\) gives \([0, 526]\) (vanishing only at \(Q\)), \([30, 694]\), \([8, 445]\), \([33, 606]\), and \([0, 605]\) (vanishing only at \(O\)). At the joins, \(d_5 \wedge v \in \{103, 262, 149, 91\} > 0\) for \(v \in \{d_0, u_0, u_1, u_2\}\) and \(u_i \wedge d_1 \in \{131, 177, 218\} > 0\). Thus every \(\pi(u_a, u_b, u_c; p, q)\) is simple.
3. Permuting the \(r\) copies of \(d_0\) among themselves preserves all \(3(r+1)(r+2)\) simple walks. For any fixed radius \(k\), a fraction \(1 - O_k(1/r)\) of the radius-\(k\) ball in \(S_m/C_m\) only transposes copies of \(d_0\), giving ball average \(\ge 3/(n-1) - O_k(n^{-2})\).
4. Openness of walk simplicity and exact depth-\(3\) unique-marking persistence (`prop:openness`) transfer (1)–(3) to a general-position perturbation. \(\square\)

*Additional falsified mechanisms:*
* **\(n = 8\) witness (non-unique marking):** \(s_8 = ((7,-3),(8,8),(21,1),(-4,-5),(-27,2),(1,10),(1,21),(-7,-34))\) has exact depth \(3\), marking \(M = \{0,1,2\}\) via \(\ell(x,y) = 5x - y\), and downward orbit \((3,5,6,4,7)\) with \(64/210 > 60/210\) (subdividing step \(3\) gives \(3r^2 + 21r + 40\) for \(r = 1..4\)).
* **Depth-2-inside-depth-3 (2-step insertion into an \((n-2)\)-cycle):** Fails fiberwise at \(n = 7, d = 3\) (\(18/30\) against threshold \(10/30\)).
* **Linear wall-crossing deformations:** Non-monotone across codimension-\(1\) walls when deforming \(n = 7, d = 3\) maximizers toward \(s^{(7)}\) or shrinking a step to \(0\).

---

## 3. Numerical extremal landscape (\(n = 7, 8, 9, 10\))

Exact \(128\)-bit integer enumeration across alternating ray sweeps, multiscale enclosing-triple weights, near-degenerate strips, \(s^{\mathrm{pent}}\) small-step insertions, and simulated annealing found no counterexamples to \(p(s) \le 2/(n-1)\):

| \(n\) | Exact depth \(d\) | Best oriented \(p(s)\) | \((n-1)p(s)\) | Ratio to \(2/(n-1)\) | Max single orbit (thresh) |
| :--- | :--- | :--- | :--- | :--- | :--- |
| \(7\) | \(3\) | \(188/720\) (\(94/360\)) | \(1.5667\) | \(0.7833\) | \(39/120\) (\(40\)) |
| \(8\) | \(3\) | \(1040/5040\) | \(1.4444\) | \(0.7222\) | \(64/210\) (\(60\)) |
| \(9\) | \(3\) | \(7484/40320\) | \(1.4849\) | \(0.7425\) | \(93/336\) (\(84\)) |
| \(10\) | \(3\) | \(45888/362880\) | \(1.1381\) | \(0.5690\) | \(130/504\) (\(112\)) |
| \(10\) | \(4\) | \(38038/362880\) | \(0.9434\) | \(0.4717\) | -- |

At \(n = 7\), genuine depth-\(3\) lists never exceeded \(188/720\) globally or \(39/120\) per orbit across \(3{,}000+\) alternating \(7\)-ray lists and \(120+\) SA restarts; the `114/360` and `42/120` values in Remark 5.10 arise on depth-\(2\) lists evaluated with a \(3\)-up/\(4\)-down functional. On extremal depth-\(3\) lists, the canonical hull-carrying chord concentrates on \(u = 1\) (\((n-1)\mathbb{P}(E_1) \in [0.81, 1.22]\)), identifying the \(6/(n-1)\) \(1\)D projection cost of \(E_1\) as the primary bottleneck between Theorem 1 and the exact conjecture \(2/(n-1)\).

---

## 4. Unweighted move-graph obstructions and \(E_1\) structure

* **Unweighted symmetric move graphs fail at depth \(3\) (`OBSTRUCTION`):** For any symmetric move graph on unoriented cycles \(S_n / D_n\), double-counting edges between simple cycles \(\mathcal{S}\) and nonsimple cycles \(\mathcal{N}\) yields \(p(s) \le \max_{\mathcal{N}} d_{\text{sim}} / (\min_{\mathcal{S}} d_{\text{non}} + \max_{\mathcal{N}} d_{\text{sim}})\). While 2-opt reversals, 3-arc cyclic block swaps, all transpositions, and far transpositions (\(d \ge 3\)) all hit the sharp \(1/3\) bound on the depth-\(1\) maximizer \(s^{(7)}\), every one of them fails on exact depth-\(3\) lists at \(n = 7, 8, 9\) by \(1.6\times\) to \(4.0\times\) (e.g., on the \(188/720\) depth-\(3\) list, the convex \(7\)-gon has \(\min_{\mathcal{S}} d_{\text{non}} = 0\) under all \(14\) 2-opt reversals, giving trivial bound \(1.000\); all transpositions give \(0.800\) at \(n=7\) and \(0.542\) on \(s_9\) vs target \(0.250\)). Likewise, single-mark cyclic-shift insertion orbits (fixing an \((n-1)\)-cycle and inserting \(u\) into all \(n-1\) gaps) fail fiberwise, reaching \(5/6\) at \(n=7\) and \(7/8\) on \(s_9\).
* **\(E_1\) bypasses \(s_9^{(r)}\), but single-mark conditional bounds cannot beat \(1\):** On \(s_9\), \(\mathbb{P}(\text{simple} \mid u_i\text{ strictly supporting}) = (0.257, 0.213, 0.243)\), giving \((n-1)\sum_{i=1}^3 \mathbb{P}(\text{simple} \land u_i\text{ supp}) = 1.413\) and \((n-1)\mathbb{P}(\text{simple} \land \exists\, u_i\text{ supp}) = 0.886\), and the sum drops further to \(1.189\) on \(s_9^{(2)}\) even as single downward orbits climb toward \(3/(n-1)\). However, on a near-depth-\(1\) multiscale list with one giant mark \(u_*\) (\(n = 8\)), \(\mathbb{P}(\text{simple} \mid u_*\text{ supp})\) reaches \(0.842\) (and approaches \(1\)), while the union over all three marks stays at \(1.694/(n-1)\) because walks supported by a small mark almost always also have \(u_*\) supporting. Hence improving \(E_1\) below \(6/(n-1)\) requires either deduplicating multi-supporting walks or coupling the two non-dominant marks \(u_i \ne u_*\) to the dominant mark \(u_*\) inside \(S^c\).
