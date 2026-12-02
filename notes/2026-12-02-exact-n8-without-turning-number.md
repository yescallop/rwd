Status: PROVED-INFORMAL (Gemini 4 Neon, independently verified in C). Complete elementary proof of `p*(8) = 2/7` without turning numbers or the Jordan Curve Theorem, via algebraic chirotope classification, 1D-IVT bimodal/corner-rectangle exclusions, and 4-vector Plucker branch-and-bound, pending Lean 4 formalization.

# Exact confirmation of MainConjecture at n = 8 without turning numbers

We resolve `Rwd.MainConjecture` for \(n = 8\) (\(p^*(8) = 2/7 = 720/2520\)) using only elementary coordinate, 1D Intermediate Value Theorem, and Grassmann-Plucker arguments. No Jordan Curve Theorem and no polygonal Hopf Umlaufsatz / turning-number theorem are used. Combined with our \(n = 7\) proof ([2026-12-02-exact-n7-without-turning-number.md](2026-12-02-exact-n7-without-turning-number.md)), this reduces `Rwd.MainConjecture` to \(n \ge 9\) with closed Tukey depth at least \(3\).

Summary of verified results:

* **Algebraic classification (`PROVED-INFORMAL`):** Every general-position \(s \in \mathcal{A}_8\) with closed Tukey depth \(\ge 3\) has exact closed Tukey depth \(3\) (depth \(4\) is impossible at \(n = 8\)) and relabels (by pure cyclic relabeling, without even needing reflection) to one of **exactly two** \(8\)-ray chirotopes, with cyclic out-degree patterns \((4,4,4,4,3,3,3,3)\) and \((4,4,3,4,3,3,4,3)\) and \(20\) origin-enclosing triples each.
* **Exact \(n = 8\) proof (`PROVED-INFORMAL`):** Combining (i) the 1D-IVT **Monotone Bimodal Opposite-Turn Lemma** (pure 1D IVT, no ray parity), (ii) the trunk's bad \(3\)-step triple exclusion (`Rwd.HighDepth.not_isSimpleWalk_of_isBadTripleOrder`), (iii) the 1D-IVT **Corner-Rectangle \(4\)-Step Rule** ([2026-12-02-corner-rectangle.md](2026-12-02-corner-rectangle.md)), and (iv) pairwise determinant acyclicity plus \(4\)-vector Grassmann-Plucker inequalities certifies \(p(s) \le 720/2520 = 2/7\) on **both** chirotopes. Upgrading (i) to global exposed-turn consistency (`Rwd.LowDepth`) tightens the exact relaxation maxima to **\(635/2520\)** and **\(658/2520\)** (strictly sharper than the turning-number bound \(700/2520\) in [2026-12-01-barriers-and-finite-exploration.md](2026-12-01-barriers-and-finite-exploration.md)).
* **Scaling note (`OPEN` / structural):** While the Corner-Rectangle \(4\)-step rule is a general all-\(n\) elementary lemma, fixed-depth-\(3\) lists have only \(O(n^2)\) origin-enclosing triples, so local \(3\)- and \(4\)-step exclusions do not directly reduce the all-\(n\) depth-\(3\) chord constant \((12 + 4\ln 3)/(n - 1)\).

---

## 1. Algebraic classification of depth-\(\ge 3\) chirotopes at \(n = 8\) (`PROVED-INFORMAL`)

**Proposition 1.** *Let \(s \in \mathcal{A}_8\) satisfy \(s_i \wedge s_j \ne 0\) for all \(i \ne j\) and have closed Tukey depth at least \(3\). Then:*

1. *\(s\) has exact closed Tukey depth \(3\), with \(\deg^+(i) := \#\{j : s_i \wedge s_j > 0\} \in \{3, 4\}\) for every \(i \in [8]\) (four vertices of out-degree \(4\) and four of out-degree \(3\)).*
2. *Up to relabeling and reflection \((x, y) \mapsto (-x, y)\) (which preserves simplicity and flips all determinant signs), \(s\) realizes one of exactly two tournaments \(T_1, T_2\) on \(\{0, 1, \dots, 7\}\), specified by \(0 \to \{1, 2, 3, 4\}\), \(\{5, 6, 7\} \to 0\), transitive chains \(1 \to 2 \to 3 \to 4\) and \(5 \to 6 \to 7\), and cross-edges \(i \to \{5, \dots, 4 + c_i\}\) (\(i \in \{1, 2, 3, 4\}\)) with:*
   - *\(T_1\) (Chirotope #1): \((c_1, c_2, c_3, c_4) = (1, 2, 3, 3)\), cyclic out-degrees \((4, 4, 4, 4, 3, 3, 3, 3)\);*
   - *\(T_2\) (Chirotope #2): \((c_1, c_2, c_3, c_4) = (1, 1, 3, 3)\), cyclic out-degrees \((4, 4, 3, 4, 3, 3, 4, 3)\).*
3. *Both \(T_1\) and \(T_2\) have exactly \(20\) origin-enclosing triples and \(8\) distinct open half-plane bipartitions (four of size \((3, 5)\) and four of size \((4, 4)\)).*

*Proof (zero trigonometry).* For each \(i \in [8]\), \(\ell_i(x) = s_i \wedge x\) vanishes only at \(s_i\), so \(\deg^+(i) + \deg^-(i) = 7\). Since closed Tukey depth is \(\ge 3\), \(\deg^+(i), \deg^-(i) \ge 3\), forcing \(\deg^+(i) \in \{3, 4\}\) and exact closed Tukey depth \(3\). Because \(\sum_{i=0}^7 \deg^+(i) = \binom{8}{2} = 28\), exactly four vertices have out-degree \(4\) and four have out-degree \(3\).

Pick \(r_0\) with \(\deg^+(r_0) = 4\). Its \(4\) out-neighbors lie in the open half-plane \(\{r_0 \wedge x > 0\}\), where \(u \to v \iff u \wedge v > 0\) is transitive by the Grassmann-Plucker identity
\[
  (r_0 \wedge u)(v \wedge w) - (r_0 \wedge v)(u \wedge w) + (r_0 \wedge w)(u \wedge v) = 0:
\]
if \(r_0 \wedge u, r_0 \wedge v, r_0 \wedge w > 0\) and \(u \wedge v, v \wedge w > 0\), then \((r_0 \wedge v)(u \wedge w) > 0\), so \(u \wedge w > 0\). Thus the out-neighbors of \(r_0\) form a unique transitive chain \(r_1 \to r_2 \to r_3 \to r_4\), and symmetrically its \(3\) in-neighbors in \(\{r_0 \wedge x < 0\}\) form a unique transitive chain \(r_5 \to r_6 \to r_7\).

The cross-edges between \(A = \{r_1, r_2, r_3, r_4\}\) and \(B = \{r_5, r_6, r_7\}\) are doubly monotone by the same Plucker identity:
* If \(r_i \to r_j\) (\(r_i \in A, r_j \in B\)) and \(i' > i\) (\(r_{i'} \in A\)), then \(r_0 \wedge r_i > 0\), \(r_0 \wedge r_{i'} > 0\), \(r_0 \wedge r_j < 0\), \(r_i \wedge r_{i'} > 0\), and \(r_i \wedge r_j > 0\), so \((r_0 \wedge r_i)(r_{i'} \wedge r_j) = (r_0 \wedge r_{i'})(r_i \wedge r_j) + (-r_0 \wedge r_j)(r_i \wedge r_{i'}) > 0\), forcing \(r_{i'} \to r_j\).
* Symmetrically, if \(r_i \to r_j\) and \(j' < j\) (\(r_{j'} \in B\)), Plucker on \((r_0, r_i, r_{j'}, r_j)\) forces \(r_i \to r_{j'}\).

Hence there exist integers \(0 \le c_1 \le c_2 \le c_3 \le c_4 \le 3\) such that \(r_i\) beats precisely \(\{r_5, \dots, r_{4+c_i}\}\) in \(B\). Out-degree \(\deg^+(r_i) = (4 - i) + c_i \in \{3, 4\}\) forces
\[
  c_1 \in \{0, 1\}, \qquad c_2 \in \{1, 2\}, \qquad c_3 \in \{2, 3\}, \qquad c_4 = 3,
\]
giving \(8\) valid tuples \((c_1, c_2, c_3, 3)\). Direct cyclic shifts alone (no reflection needed) partition all \(8\) tuples into precisely two equivalence classes:
* \((0,1,2,3)\) (shift \(+5\)), \((1,1,2,3)\) (shift \(+6\)), \((1,2,2,3)\) (shift \(+7\)), \((1,2,3,3)\) (shift \(0\)) all have cyclic out-degree pattern \((4,4,4,4,3,3,3,3)\) and are isomorphic to \(T_1\);
* \((0,1,3,3)\) (shift \(+5\)), \((0,2,2,3)\) (shift \(+7\)), \((0,2,3,3)\) (shift \(+2\)), \((1,1,3,3)\) (shift \(0\)) all have cyclic out-degree pattern \((4,4,3,4,3,3,4,3)\) and are isomorphic to \(T_2\).

Counting directed \(3\)-cycles \(a \to b \to c \to a\) gives \(20\) origin-enclosing triples in both \(T_1\) and \(T_2\), and sweeping the \(8\) ray normals \(\pm (s_i \wedge x)\) with infinitesimal perturbations yields the \(8\) open half-plane bipartitions. \(\square\)

---

## 2. Zero-turning-number elementary exclusion toolkit (`PROVED-INFORMAL`)

Let \(s \in \mathcal{A}_8\) be in strong general position: \(s_i \wedge s_j \ne 0\) for all \(i \ne j\), and all \(\binom{8}{2} = 28\) positive magnitudes \(D_{ij} := |s_i \wedge s_j|\) are pairwise distinct (an open dense subset of \(\mathcal{A}_8\), reachable within any \(\delta > 0\) of \(s\) without decreasing \(p(s)\) by Proposition 5.5, `prop:openness`). Every cyclic ordering \(\pi\) of \([8]\) is tested by four purely elementary rules:

1. **Monotone Bimodal Opposite-Turn Lemma (1D IVT, no ray parity):** For any open half-plane bipartition \((U, D)\) of \([8]\) (certified by an explicit perturbed ray normal \(\ell(x) = \pm s_k \wedge x - \varepsilon \langle s_k, x\rangle\)), if \(\pi\) visits \(U\) in a single contiguous block \((u_1, \dots, u_p)\) and \(D\) in a single contiguous block \((d_1, \dots, d_q)\) with \((d_q \wedge u_1)(u_p \wedge d_1) < 0\), then \(\gamma_{s,\pi}\) is not simple. (Proved in 10 lines by 1D IVT on horizontal separation \(h(z)\) with \(\varepsilon = \frac{1}{3}\min(\ell(u_1), \ell(u_p), -\ell(d_1), -\ell(d_q))\); strictly subsumes `lem:twochain`.)
   - *Optional upgrade (`Rwd.LowDepth` exposed-turn consistency):* On a simple polygon, a single global orientation sign \(\sigma \in \{+1, -1\}\) governs every strictly exposed vertex (`not_isSimpleWalk_of_top_bot_left`), so for every half-plane \((U, D)\), \(\sigma\) must appear among both the local-maxima turns \(u \to d\) and the local-minima turns \(d \to u\). If neither \(\sigma = +1\) nor \(\sigma = -1\) is compatible with all \(8\) half-planes, \(\gamma_{s,\pi}\) is not simple.

2. **Bad \(3\)-step triples (`Rwd.HighDepth.not_isSimpleWalk_of_isBadTripleOrder`):** For each of the \(20\) origin-enclosing triples \(T = \{a, b, c\}\), the unique pair attaining \(\max(D_{ab}, D_{bc}, D_{ac})\) determines a unique bad middle \(m(T) \in \{a, b, c\}\). Any cycle containing the other two steps flanking \(m(T)\) consecutively in either order is not simple.

3. **Corner-Rectangle \(4\)-Step Rule (1D IVT, [2026-12-02-corner-rectangle.md](2026-12-02-corner-rectangle.md)):** Let \(T_1 = \{w_L, u, v\}\) and \(T_2 = \{u, v, w_R\}\) be two distinct origin-enclosing triples sharing an unordered pair \(\{u, v\}\) (so \(w_L \ne w_R\)). Because \(\{w_L, u, v\}\) and \(\{u, v, w_R\}\) enclose \(0\), both \(w_L\) and \(w_R\) lie in the open positive cone generated by \((-u, -v)\). Writing \(-w_L = \lambda_L u + \mu_L v\) via Cramer's rule gives
   \[
     -w_L \in [0, u] + [0, v]
     \iff \max(\lambda_L, \mu_L) \le 1
     \iff D_{uv} = \max(D_{uv}, D_{w_L u}, D_{w_L v})
     \iff m(T_1) = w_L,
   \]
   and symmetrically \(-w_R \in [0, u] + [0, v] \iff m(T_2) = w_R\). By the Corner-Rectangle Lemma (a 10-line 1D-IVT argument in the \((u, v)\) basis on the two disjoint \(1\)-step words \(w_L\) and \(w_R\)), if \(m(T_1) \ne w_L\) **and** \(m(T_2) \ne w_R\), then **no simple cycle can contain \((w_L, u, v, w_R)\), \((w_L, v, u, w_R)\), or their reversals consecutively**. (Each chirotope \(T_1, T_2\) has \(50\) such shared-edge triple pairs, adding zero new branching variables.)

4. **Determinant-order acyclicity and \(4\)-vector Grassmann-Plucker pruning:** On the \(28\) distinct positive numbers \(D_{ij}\), each choice \(m(\{a, b, c\}) = a\) imposes the strict inequalities \(D_{bc} > D_{ab}\) and \(D_{bc} > D_{ac}\). The resulting directed graph on the \(28\) pairs must be **acyclic**. Furthermore, for every \(4\)-subset \(\{i, j, k, l\} \subset [8]\), the Grassmann-Plucker identity
   \[
     (s_i \wedge s_j)(s_k \wedge s_l) - (s_i \wedge s_k)(s_j \wedge s_l) + (s_i \wedge s_l)(s_j \wedge s_k) = 0
   \]
   has one term of opposite sign to the other two (fixed purely by the chirotope), yielding two strict product inequalities \(A \cdot B > C \cdot D\) per \(4\)-subset (\(140\) inequalities total). Each forbids both \((C > A \land D > B)\) and \((C > B \land D > A)\) in the transitive closure of the \(28\)-pair DAG.

---

## 3. Exact certification of \(p^*(8) = 2/7\) (`PROVED-INFORMAL`)

**Theorem 1.** *For every closed step list \(s \in \mathcal{A}_8\), \(p(s) \le \frac{2}{7}\). Combined with \(p(s^{(8)}) = \frac{2}{7}\), this proves \(p^*(8) = \frac{2}{7}\) and reduces `Rwd.MainConjecture` to \(n \ge 9\) with closed Tukey depth at least \(3\).*

*Proof.* Collinear lists have \(p(s) = 0\). Lists of closed Tukey depth \(\le 2\) satisfy \(p(s) \le 2/7\) by `Rwd.DepthTwo`. Otherwise take a strong general-position perturbation \(s' \in \mathcal{A}_8\) within \(\delta\) of \(s\) preserving all simple walks (`prop:openness`). If \(s'\) drops to depth \(\le 2\), `Rwd.DepthTwo` applies; otherwise Proposition 1 relabels \(s'\) (up to reflection) to \(T_1\) or \(T_2\).

We run an exact dynamic-order branch-and-bound over the \(20\) origin-enclosing triples on the \(2{,}520\) unoriented cycles in \(S_8 / D_8\) (target \(\le 720\)), maintaining the surviving cycle bitset (`BitVec`) and the \(28\)-node transitive-closure DAG for acyclicity and the \(140\) Plucker inequalities. Every branch is pruned once either (a) the DAG acquires a cycle or violates a Plucker inequality, or (b) the surviving cycle count drops to \(\le 720\). Both chirotopes certify completely:

| Chirotope | Half-plane filter | Pre-triple survivors (of 2520) | Rules active | Exact max survivors | Certify \(\le 720\) nodes | Certify \(\le 720\) leaves | Runtime (C) |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| \(T_1\) `(4,4,4,4,3,3,3,3)` | Pure 1D-IVT bimodal | \(1892\) | acyc + Plucker + CR (50) | \(\le 720\) | \(1{,}132{,}150\) | \(383{,}587\) | `0.54s` |
| \(T_2\) `(4,4,3,4,3,3,4,3)` | Pure 1D-IVT bimodal | \(1940\) | acyc + Plucker + CR (50) | \(\le 720\) | \(1{,}693{,}611\) | \(537{,}759\) | `0.79s` |
| \(T_1\) `(4,4,4,4,3,3,3,3)` | Global exposed-turn | \(1779\) | acyc + Plucker + CR (50) | **\(635\)** | \(752{,}458\) | \(253{,}742\) | `0.37s` |
| \(T_2\) `(4,4,3,4,3,3,4,3)` | Global exposed-turn | \(1872\) | acyc + Plucker + CR (50) | **\(658\)** | \(1{,}302{,}983\) | \(421{,}072\) | `0.62s` |

Ablation diagnostics confirming necessity of each ingredient without turning numbers:
* Dropping Corner-Rectangle (`cr = 0`) stalls just above \(720\): \(T_1\) admits an acyclic Plucker-consistent assignment with \(728\) survivors, and \(T_2\) admits one with \(723\) survivors.
* Dropping Plucker (`pl = 0`) leaves the search tree above \(2 \times 10^7\) nodes.
* Including both Plucker and Corner-Rectangle drops the exact maxima to \(635/2520\) and \(658/2520\) -- \(62\) to \(85\) cycles below \(720\), and \(42\) to \(65\) cycles sharper than the turning-number relaxation (`700/2520`). With fail-first dynamic branching (picking the unassigned triple minimizing valid children / max surviving popcount), certifying \(\le 720\) with pure 1D-IVT bimodal filtering visits only **\(85{,}423\) nodes** on \(T_1\) and **\(147{,}039\) nodes** on \(T_2\).

Thus \(p(s) \le p(s') \le 720/2520 = 2/7\) in every case. \(\square\)

---

## 4. Scaling beyond \(n = 7, 8\) (`OPEN` / structural note)

1. **Why Corner-Rectangle + Plucker does not immediately slash the all-\(n\) depth-\(3\) chord bound \((12 + 4\ln 3)/(n - 1)\):** At fixed depth \(d = 3\) and large \(n\), an arbitrary list has only \(O(n^2)\) origin-enclosing triples (out of \(\binom{n}{3}\)), so a random \(4\)-step window in the complementary chain \(S^c\) hits a Corner-Rectangle quadruple with probability \(O(1/n)\). Consequently, local \(3\)- and \(4\)-step exclusions give sharp finite-\(n\) certificates (closing \(n = 7\) and \(n = 8\) completely without turning numbers) and strong high-depth decay, but do not by themselves cut the \(O(1/n)\) constant of \(E_1, E_2, E_3\) at fixed depth \(3\).
2. **Lean 4 formalization path:** Both \(n = 7\) (`113/360 <= 120/360`, ~\(65\text{k}\)--\(100\text{k}\) nodes on `BitVec 248`) and \(n = 8\) (`635/2520` and `658/2520 <= 720/2520`, \(85\text{k}\) and \(147\text{k}\) nodes on `BitVec 1892`/`1940` using pure 1D-IVT bimodal filtering) require only elementary lemmas already in `Rwd/` plus the 10-line 1D-IVT proofs of Monotone Bimodal Opposite-Turn and the Corner-Rectangle \(4\)-Step Rule, with zero turning-number machinery.
