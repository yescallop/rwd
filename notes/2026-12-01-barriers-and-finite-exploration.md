# Obstructions, Counting Limits, and Finite Relaxation Post-Mortem

Status: `PROVED-INFORMAL` / `DEAD-END` (distilled from exploratory notes by OpenAI GPT-6.2 Astra in PR #1; not formalized in Lean).

## 1. Bounded-Window + Turning-Number Obstruction

**Claim.** For any fixed window size $b \ge 3$, there exists a sequence of admissible zero-sum lists $s^{(m)}$ (in general position after an arbitrarily small zero-sum perturbation) for which the fraction of permutations having **both** total turning number $\pm 1$ **and** every cyclic window of at most $b$ consecutive steps simple as an open chain has strictly positive $\liminf$.

**Construction.** Take $m$ copies of $D = (1, 0)$ and $q$ copies each of $A = (-m/(2q), 1)$ and $B = (-m/(2q), -1)$, with $K := 2q$ and $K / \sqrt{m} \to c > 0$. This zero-sum list has Tukey depth $q = \Theta(\sqrt{m})$. Consider the subevent where:
- among the $K$ gaps between the $K$ rare ($A, B$) steps, **exactly one** gap is empty,
- the two rare steps flanking that empty gap have opposite types ($A$ and $B$), and
- every other gap contains at least $b$ copies of $D$.

Each isolated rare step makes zero net turn from $D$ back to $D$, while the adjacent $(A, B)$ or $(B, A)$ pair encloses the origin with $D$ and produces total turning number $\pm 1$. Every cyclic window of length $\le b$ contains either at most one rare step (so its horizontal segments lie at distinct heights) or the single adjacent opposite pair (whose horizontal rays precede $(0, 0)$ and follow $(-m/q, 0)$, remaining disjoint once $b < m/q$). By stars-and-bars, this subevent has probability
$$
\frac{K q}{m + K - 1} \frac{\binom{m + K - 2 - b(K - 1)}{K - 2}}{\binom{m + K - 2}{K - 2}}
\;\longrightarrow\; \frac{c^2}{2} e^{-b c^2} > 0.
$$
**Takeaway:** Local bounded-window crossing tests combined with total turning number cannot even imply $p^*(n) \to 0$; genuinely global constraints are essential.

## 2. Sharpness of the Isolated 1D Marked-Seam Event

In the first-arc cyclic marked-seam problem (length $k$ with $u \ge 2$ marked increments and zero total sum), assign one marked increment $-(u - 1)$, $u - 1$ marked increments $+1$, and $k - u$ unmarked increments $0$. The cyclic height attains its unique maximum immediately before the $-(u - 1)$ step, with both incident steps marked if and only if the predecessor of $-(u - 1)$ is one of the $u - 1$ positive marks. This occurs with probability $(u - 1)/(k - 1)$.

**Takeaway:** Any bound working solely on the isolated 1D marked-seam event cannot eliminate all dependence on the mark count $u$; improving `Rwd.LowDepth` from $O(d(1+\ln d)H_{n-2}/n)$ toward $O(1/n)$ requires coupling additional 2D geometry (or multiple chords).

## 3. Finite Angular-Relaxation Post-Mortem ($n = 7, 8, 9$)

For general-position lists of depth $\ge 3$, encoding step directions on $2n$ antipodal angular slots and filtering unoriented cyclic orders by (a) total signed turning number $\pm 1$ and (b) one forbidden middle per origin-enclosing triple gives a purely combinatorial relaxation:
- **$n = 7$** (1 orbit, 14 triples): exhaustive relaxation bound is $106 \le 120 = \frac{1}{3} \cdot 360$.
- **$n = 8$** (2 orbits, 20 triples): branch-and-bound relaxation certifies $700 \le 720 = \frac{2}{7} \cdot 2520$.
- **$n = 9$** (relaxation breaks down): on slot pattern $(0,1,2,4,6,8,12,14,16)$, abstract middle assignments survive with $5130 > 5040 = \frac{1}{4} \cdot 20160$ orders. Individual infeasible assignments can be ruled out by four-vector Grassmann–Plücker inequalities or zero-sum determinant contradictions, but the pure angular relaxation no longer suffices and bitmask enumeration does not scale. Moreover, all $52$ strict triple-middle comparisons of the second $5130$-order witness are simultaneously realized by an explicit non-zero-sum vector list, showing that closure-free determinant/Plücker relations alone cannot eliminate it.

*(None of the $n = 7, 8$ bitmask certificates are formalized in Lean; formalizing them would require a polygonal Hopf Umlaufsatz / Jordan-curve turning-number theorem in Lean while not advancing general $n$.)*

## 4. Adjacent-Step Contraction Is Not Universally Simplicity-Preserving

Exact enumeration of a $7$-step list ($184$ simple walks out of $720$ rooted orderings) found simple walks with only $4$, $5$, $6$, or $7$ simplicity-preserving adjacent step-merges ($10$, $48$, $38$, and $88$ walks, respectively). Thus contracting an arbitrary adjacent pair of steps can break simplicity; any inductive proof on $n$ via edge contraction must control both the number of valid contractions and the number of inverse expansions.
