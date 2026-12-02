Status: PROVED-INFORMAL / PARTIAL (closes all subcritical depth $d_{\mathrm{core}}^*(C, T) \le n^{1/2-\delta_0}$ and sharpens critical-depth heavy core to $O(n^{-1/2 + \varepsilon/2 + \varepsilon\alpha}(\ln n)^{5/2})$; full $\alpha$-independent critical-depth suppression remains OPEN).

# Conditional Block-RWD Suppression for Heavy Core Labels

**Summary.** We analyze the conditional block-RWD target lemma from [non-supporting-exposed-edges.md](2026-12-02-non-supporting-exposed-edges.md) Theorem 2: given a general-position closed list $s$ of length $n$ with core $C$ of size $k \asymp n^{1/2+\alpha}$, tail $T$ in an open semicircle $I_{\mathrm{tail}}$, an unordered multiset $\mathcal{W}$ of $k$ tagged tail gap words ($e = O(n^{2\alpha})$ empties, random-gap hit sum $D \le 16\ln n$), and a fixed heavy label $u \in H_{\mathrm{core}}$ ($W_u^{\mathrm{ne}} \ge k^{1-\varepsilon}/2$), bound $\Pr(\text{simple} \mid \mathcal{W}, E_u^{\mathrm{empty}})$. We establish four elementary results (all free of the Jordan Curve Theorem):

1. **Unconditional Alternating-Walk Supporting Chord Bound (Theorem 1):** For *every* linear functional $\phi \ne 0$ with $\phi \le 0$ on $T$, letting $d_\phi(C) = \#\{c \in C : \phi(c) > 0\}$, we prove unconditionally (without using $u \in H_{\mathrm{core}}$ or $D \le 16\ln n$) that
   

   $$
   \Pr\bigl(\text{the full } n\text{-step polygon is simple} \mid \mathcal{W}, E_u^{\mathrm{empty}}\bigr) \le \frac{(6 + 16 H_{k-2})\, d_\phi(C)}{k - 1}.
   $$

   
   The proof introduces an exact 1D shift-and-swap bijection for independent alternating walks paired with the marked-maximum gap-swap lemma of [marked-maximum-gap-swap.md](2026-12-02-marked-maximum-gap-swap.md).

2. **Sharpened Heavy-Core Count and Subcritical Closure (Theorem 2):** Counting only nonempty weights $M^{\mathrm{ne}} \le \frac{1}{2}kD$ sharpens the heavy-core count from $O(n^{\varepsilon/2 + 3\alpha})$ to $\vert{}H_{\mathrm{core}}\vert{} \le 2 k^{\varepsilon} D = O(n^{\varepsilon/2 + \varepsilon\alpha}\ln n)$. Combining this with Theorem 1 **completely closes the heavy-core case** whenever $d_{\mathrm{core}}^*(C, T) := \min_{\phi \le 0 \text{ on } T} d_\phi(C) \le n^{1/2 - \delta_0}$ (in particular for all closed Tukey depths $d \le n^{1/2 - \delta_0}$), yielding $O(n^{-1/2 - \delta_0/256})$. At critical depth $d = O(\sqrt{n\ln n})$, the $n^{\alpha}$ factor cancels completely, giving $O(n^{-1/2 + \varepsilon/2 + \varepsilon\alpha}(\ln n)^{5/2})$ across all $u \in H_{\mathrm{core}}$ (within an arbitrarily small $n^{\varepsilon/2}$ of $n^{-1/2}$).

3. **Heavy-Hub Half-Plane Concentration via Coverage (Theorem 3):** Combining $W_u^{\mathrm{ne}} \ge k^{1-\varepsilon}/2$ with $D \le 16\ln n$ and the coverage lemma of [lacunary-crossings.md](2026-12-02-lacunary-crossings.md) yields at least $\frac{1}{8}k^{1-\varepsilon}$ words $W \in \mathcal{B}' \subset \mathcal{W}^{\mathrm{ne}}$ each admitting a linear functional $\phi_W$ with $\#\{c \in C : \phi_W(c) > \phi_W(-W)\} \le 12 k^{(1+\varepsilon)/2}\sqrt{\ln n}$. Whenever any $W \in \mathcal{B}'$ satisfies $\phi_W \le 0$ on $T$ and $\phi_W(-W) \le 0$, Theorem 1 immediately gives $O(k^{-(1-\varepsilon)/2}(\ln n)^{3/2})$.

4. **Sharp Obstructions to Naive Block-Level High-Depth and Open-Chain Proofs (Theorem 4):** We construct (a) an explicit integer triple of 2-segment blocks $(c_j, W_j)$ with all tail words $W_j$ in a $3^\circ$ cone around $(-1, 0)$ whose contracted vectors $b_j = c_j + W_j$ strictly positively span $\mathbb{R}^2$, yet all $6$ consecutive concatenations are strictly simple; and (b) an explicit general-position heavy-hub family at critical depth $d_{\mathrm{core}}^*(C, T) = \Theta(k)$ ($W_u^{\mathrm{ne}} = \Theta(k)$, $D = O(1)$, $e = 1$) where the entire $(k-1)$-block open chain $Q$ excluding $u$ is deterministically simple with probability $1$.

## 1. Setup and 1D Alternating-Walk Lemmas

Work in the general-position setup of [exposed-corner-reduction.md](2026-12-02-exposed-corner-reduction.md): $s = (s_1, \dots, s_n)$ is a closed list in $\mathbb{R}^2$ in general position, partitioned into a core $C$ of size $k \ge 4$ and a tail $T = \{1, \dots, n\} \setminus C$ whose step directions lie in a closed angular interval $I_{\mathrm{tail}}$ of width $< \pi$. Condition on an unordered multiset $\mathcal{W}$ of $k$ tagged tail gap words (with $e \ge 1$ empty words) and on the event $E_u^{\mathrm{empty}}$ that the gap immediately **after** a fixed core label $u \in C$ is empty (the case before $u$ is symmetric).

Rooting the core cycle at slot $0$ (label $u$, followed by gap $0$ holding $\varnothing$), the remaining $k - 1$ core labels $C' = C \setminus \{u\}$ and the remaining $k - 1$ words $\mathcal{W}' = \mathcal{W} \setminus \{\varnothing\}$ occupy slots $1, \dots, k - 1$ and gaps $1, \dots, k - 1$ in independent uniform linear orders:

$$
u,\; \varnothing,\; c_{\sigma(1)},\; W_{\tau(1)},\; c_{\sigma(2)},\; W_{\tau(2)},\; \dots,\; c_{\sigma(k-1)},\; W_{\tau(k-1)}.
$$

We first establish three elementary 1D bounds for alternating walks of independent uniform linear orders.

### Lemma 1.1 (Unmarked Alternating-Walk Cycle Bound)

*Let* $X = (x_1, \dots, x_r) \in \mathbb{R}^r$ *and* $Y = (y_1, \dots, y_{r-1}) \in \mathbb{R}^{r-1}$ *(*$r \ge 1$*) satisfy* $\sum_{i=1}^r x_i + \sum_{j=1}^{r-1} y_j = 0$*. Draw* $(\sigma, \tau)$ *uniformly from* $S_r \times S_{r-1}$*, forming the* $(2r-1)$*-step alternating walk* $x_{\sigma(1)}, y_{\tau(1)}, x_{\sigma(2)}, \dots, y_{\tau(r-1)}, x_{\sigma(r)}$*. Let* $G(X, Y)$ *be the event that all* $2r - 2$ *intermediate partial sums are strictly positive. Then*

$$
\Pr\bigl(G(X, Y)\bigr) \le \frac{1}{r}.
$$

*Proof.* The case $r = 1$ is trivial ($1/1 = 1$). Assume $r \ge 2$. Write $(x_1, \dots, x_r)$ and $(y_1, \dots, y_{r-1})$ for a realization $(\sigma, \tau) \in G(X, Y)$, with vertex heights $h(0) = 0$, $h(2i-1) = \sum_{j=1}^i x_j + \sum_{j=1}^{i-1} y_j > 0$ ($1 \le i \le r-1$), $h(2i) = \sum_{j=1}^i (x_j + y_j) > 0$ ($1 \le i \le r-1$), and $h(2r-1) = 0$.

Define a map $\Psi : G(X, Y) \times \{0, 1, \dots, r-1\} \to S_r \times S_{r-1}$ as follows. For $s = 0$, set $\Psi((\sigma, \tau), 0) = (\sigma, \tau)$. For $s \in \{1, \dots, r-1\}$, define $(\sigma^{(s)}, \tau^{(s)})$ by cyclic shift of $\sigma$ and shift-with-swap of $\tau$:

$$
\sigma^{(s)} = (x_{s+1}, \dots, x_r, x_1, \dots, x_s), \qquad \tau^{(s)} = (y_{s+1}, \dots, y_{r-1}, y_s, y_1, \dots, y_{s-1}),
$$


so $y_s$ moves from after $x_s$ into $y$-slot $r - s$ (between $x_r$ and $x_1$).

We check that $\Psi$ is injective. For $s = 0$, every intermediate vertex of $(\sigma^{(0)}, \tau^{(0)})$ is strictly positive, so the global minimum height is $0$ (attained at the boundary). For $s \in \{1, \dots, r-1\}$, trace the vertex heights of $(\sigma^{(s)}, \tau^{(s)})$ starting from $0$:

* Along $x_{s+1}, y_{s+1}, \dots, x_r$, each vertex has height $h(j) - h(2s)$ ($2s \le j \le 2r-1$), hitting $-h(2s) < 0$ immediately after $x_r$, while every earlier vertex has height $> -h(2s)$ because $h(j) > 0$ for $j < 2r-1$.

* Across the swapped step $y_s$ (at $y$-slot $r - s$), the height moves from $-h(2s)$ to $-h(2s) + y_s = -h(2s-1) < 0$.

* Along $x_1, y_1, \dots, x_s$, each vertex has height $-h(2s-1) + h(j)$ ($1 \le j \le 2s-1$), staying strictly above $-h(2s-1)$ because $h(j) > 0$ for $1 \le j \le 2s-2$, and returning to $0$ after $x_s$.

Thus, for $s \ge 1$, the global minimum height of $(\sigma^{(s)}, \tau^{(s)})$ is $\min(-h(2s), -h(2s-1)) < 0$, attained exclusively at the start of $y$-slot $r - s$ (if $y_s > 0$), exclusively at the end of $y$-slot $r - s$ (if $y_s < 0$), or exclusively at both endpoints of $y$-slot $r - s$ (if $y_s = 0$). Hence the index $s \in \{0, 1, \dots, r-1\}$ is uniquely determined by $(\sigma^{(s)}, \tau^{(s)})$, and inverting the shift-and-swap uniquely recovers $(\sigma, \tau)$. Since $\vert{}S_r \times S_{r-1}\vert{} = r!(r-1)!$, we conclude $r\vert{}G(X, Y)\vert{} \le r!(r-1)!$, i.e., $\Pr(G(X, Y)) \le 1/r$. QED.

### Lemma 1.2 (Marked Alternating-Walk Positivity Bound)

*In the setting of Lemma 1.1 with* $r \ge 2$*, let* $M \subset \{1, \dots, r\}$ *be a set of* $m = \vert{}M\vert{}$ *marked indices, and let* $G_M(X, Y) = G(X, Y) \cap \{\sigma(1) \in M,\; \sigma(r) \in M\}$*. Then*

$$
\Pr\bigl(G_M(X, Y)\bigr) \le \frac{2(m - 1)_+}{r(r - 1)}.
$$

*Proof.* View any $(\sigma', \tau') \in S_r \times S_{r-1}$ as a rooted cyclic walk of $r$ elements of $X$ alternating with $\tilde{Y} = Y \cup \{\mathbf{0}_{\mathrm{root}}\}$ by placing a dummy zero word $\mathbf{0}_{\mathrm{root}} = 0$ in the boundary gap between $\sigma'(r)$ and $\sigma'(1)$. Under uniform $(\sigma', \tau') \in S_r \times S_{r-1}$, this produces a uniform cyclic order of $X$ together with an independent uniform assignment of $\tilde{Y}$ to the $r$ gaps of $X$ (counted bijectively: $(r-1)! \cdot r! = r!(r-1)!$, rooting at the unique gap holding $\mathbf{0}_{\mathrm{root}}$).

Under the injective map $\Psi$ of Lemma 1.1, every image $(\sigma^{(s)}, \tau^{(s)}) \in \Psi(G_M(X, Y) \times \{0, \dots, r-1\})$ has its unique winning gap (the gap containing the global minimum of all $2r$ cyclic vertices, holding word $y_{\mathrm{win}} = \mathbf{0}_{\mathrm{root}}$ if $s = 0$ and $y_{\mathrm{win}} = y_s$ if $s \ge 1$) flanked by the two marked elements $x_r, x_1 \in M$. Split $\operatorname{Im}(\Psi)$ into two subevents:

* If $y_{\mathrm{win}} \le 0$: pair each $x \in X$ with the word of $\tilde{Y}$ immediately **after** it. Conditional on this pairing, the $r$ resulting block sums are in uniform cyclic order with $m$ marks and sum to $0$. The end of the winning gap is the unique minimum of all $r$ block-boundary vertices and is flanked by two marked blocks. By the exact 1D marked-maximum gap-swap inequality of [marked-maximum-gap-swap.md](2026-12-02-marked-maximum-gap-swap.md) §1 (applied to negated heights), this event has probability at most $(m - 1)_+/(r - 1)$.

* If $y_{\mathrm{win}} > 0$: pair each $x \in X$ with the word of $\tilde{Y}$ immediately **before** it. Conditional on this pairing, the $r$ resulting block sums are again in uniform cyclic order with $m$ marks and sum to $0$, and the start of the winning gap is the unique minimum of all $r$ block-boundary vertices, flanked by two marked blocks. By [marked-maximum-gap-swap.md](2026-12-02-marked-maximum-gap-swap.md) §1, this event also has probability at most $(m - 1)_+/(r - 1)$.

Summing the two subevents yields $r \Pr(G_M(X, Y)) \le 2(m - 1)_+/(r - 1)$. QED.

### Lemma 1.3 (Averaged Root-Position Bounds with Fixed $(u, \varnothing)$)

*Let* $u \in \mathbb{R}$ *be a fixed real increment.*

1. *(Unmarked complementary arc.)* *Let* $X_{\mathrm{rest}} \in \mathbb{R}^{s-1}$ *and* $Y_{\mathrm{rest}} \in \mathbb{R}^s$ *(*$s \ge 1$*) satisfy* $u + \sum X_{\mathrm{rest}} + \sum Y_{\mathrm{rest}} = 0$*. For each* $p \in \{0, \dots, s-1\}$*, place* $u$ *at* $X$*-slot* $p$ *and* $\varnothing = 0$ *at* $Y$*-slot* $p + 1$ *(immediately after* $u$*), fill the remaining* $s - 1$ $X$*-slots uniformly with* $X_{\mathrm{rest}}$ *and the remaining* $s$ $Y$*-slots uniformly with* $Y_{\mathrm{rest}}$*, and let* $q_p$ *be the probability that all* $2s - 1$ *intermediate partial sums of the resulting* $2s$*-step walk (after omitting* $\varnothing$*) are strictly positive. Then*
   

   $$
   \sum_{p=0}^{s-1} q_p \le 1.
   $$

2. *(Marked arc with internal* $(u, \varnothing)$*.)* *Let* $r \ge 3$*,* $X_{\mathrm{rest}} \in \mathbb{R}^{r-1}$ *with* $m$ *marked indices* $M_{\mathrm{rest}} \subset \{1, \dots, r-1\}$*, and* $Y_{\mathrm{rest}} \in \mathbb{R}^{r-2}$ *satisfy* $u + \sum X_{\mathrm{rest}} + \sum Y_{\mathrm{rest}} = 0$*. For each* $p \in \{1, \dots, r-2\}$*, place* $u$ *at internal* $X$*-slot* $p$ *and* $\varnothing = 0$ *immediately after* $u$*, fill the remaining* $r - 1$ $X$*-slots uniformly with* $X_{\mathrm{rest}}$ *and the remaining* $r - 2$ $Y$*-slots uniformly with* $Y_{\mathrm{rest}}$*, and let* $q_p^{\mathrm{Arc\,1}}$ *be the probability that both the first and last* $X$*-elements lie in* $M_{\mathrm{rest}}$ *and all intermediate partial sums are strictly positive. Then*
   

   $$
   \sum_{p=1}^{r-2} q_p^{\mathrm{Arc\,1}} \le \frac{2(m - 1)_+}{r - 2}.
   $$

*Proof.*
**Part 1.** Omitting the zero step $\varnothing$ after $u$, the $2s$-step walk is

$$
y_0, x_0, y_1, x_1, \dots, y_p, u,\; x_{p+1}, y_{p+1}, \dots, x_{s-1}, y_{s-1},
$$


where $X_2 = \{u\} \cup X_{\mathrm{rest}}$ has size $s$ and $Y_{\mathrm{rest}}$ has size $s$. Group the steps into $s$ consecutive pairs: $(y_j, x_j)$ for $0 \le j \le p$ (with $x_p = u$) and $(x_j, y_j)$ for $p + 1 \le j \le s - 1$. Every partial sum of the first $j$ pairs ($1 \le j \le s - 1$) is an actual intermediate vertex of the walk (including for $p = s - 1$, where the $s$-th pair ends at $u$ at height $0$). When $p$ is chosen uniformly in $\{0, \dots, s-1\}$, $X_2$ is in uniform linear order and $Y_{\mathrm{rest}}$ is in independent uniform linear order. Conditioning on the resulting pairing $\pi : X_2 \to Y_{\mathrm{rest}}$, the $s$ pair sums $z_j = x_j + y_j$ sum to $0$ and appear in uniform linear order. By the classical Cycle Lemma, at most $1$ of the $s$ cyclic shifts of $(z_0, \dots, z_{s-1})$ has all $s - 1$ proper partial sums strictly positive. Thus $\frac{1}{s}\sum_{p=0}^{s-1} q_p \le \frac{1}{s}$, proving $\sum_{p=0}^{s-1} q_p \le 1$.

**Part 2.** Let $\Omega_p = S(X_{\mathrm{rest}}) \times S(Y_{\mathrm{rest}})$ ($|\Omega_p| = (r-1)!(r-2)!$), and let $G_p \subset \Omega_p$ be the good event at slot $p$. Let $\Omega_{\mathrm{cyc}}$ be the space of pairs $(\mathrm{cyc}_X, \pi')$ consisting of a cyclic order $\mathrm{cyc}_X$ of $X = \{u\} \cup X_{\mathrm{rest}}$ and a bijection $\pi' : X_{\mathrm{rest}} \to \tilde{Y} = Y_{\mathrm{rest}} \cup \{\mathbf{0}_{\mathrm{root}}\}$ assigning $\tilde{Y}$ to the $r - 1$ gaps after $X_{\mathrm{rest}}$ (keeping $\varnothing = 0$ fixed immediately after $u$). Note $|\Omega_{\mathrm{cyc}}| = (r-1)!(r-1)! = (r-1)|\Omega_p|$.

For each $p \in \{1, \dots, r-2\}$, each $(p, \sigma, \tau) \in G_p$, and each $s \in \{0, \dots, r-1\} \setminus \{p\}$ ($r - 1$ choices), define $\Phi(p, \sigma, \tau, s) \in \Omega_{\mathrm{cyc}}$ by keeping the induced cyclic order $\mathrm{cyc}_X$ of $(x_0, \dots, x_{p-1}, u, x_{p+1}, \dots, x_{r-1})$ and swapping $\mathbf{0}_{\mathrm{root}}$ (initially in the boundary gap after $x_{r-1}$) with the word $y_s \in Y_{\mathrm{rest}}$ after $x_s$ (for $s = r - 1$, no swap). By the identical height-shift calculation as in Lemma 1.1, in $\Phi(p, \sigma, \tau, s)$ the global minimum of all vertices of the cyclic walk is attained exclusively at the endpoint(s) of the gap between $x_{r-1}$ and $x_0$ (holding $y_{\mathrm{win}} = y_s$, or $\mathbf{0}_{\mathrm{root}}$ if $s = r-1$). This uniquely identifies the winning gap (recovering $(x_0, \dots, x_{r-1})$ and $p$), and the location of $\mathbf{0}_{\mathrm{root}}$ uniquely identifies $s$ (recovering $\tau$). Thus $\Phi$ is injective, so

$$
\sum_{p=1}^{r-2} q_p^{\mathrm{Arc\,1}} = \frac{(r-1)\sum_{p=1}^{r-2} \vert{}G_p\vert{}}{|\Omega_{\mathrm{cyc}}|} = \Pr_{\Omega_{\mathrm{cyc}}}\bigl(\operatorname{Im}(\Phi)\bigr).
$$

Every $(\mathrm{cyc}_X, \pi') \in \operatorname{Im}(\Phi)$ has its winning gap flanked by $x_{r-1}, x_0 \in M_{\mathrm{rest}}$ with $u \notin \{x_{r-1}, x_0\}$. Split by the sign of $y_{\mathrm{win}}$:

* If $y_{\mathrm{win}} \le 0$: pair each $x \in X_{\mathrm{rest}}$ with $\pi'(x)$ immediately after it, and pair $u$ with $\varnothing$. Conditional on $\pi'$, these $r$ blocks are in uniform cyclic order with $m$ marks ($M_{\mathrm{rest}}$), and the end of the winning gap is the unique minimum of the $r$ block-boundary vertices, flanked by two marks. By [marked-maximum-gap-swap.md](2026-12-02-marked-maximum-gap-swap.md) §1, this has probability at most $(m-1)_+/(r-1)$.

* If $y_{\mathrm{win}} > 0$: condition on the element $v \in X_{\mathrm{rest}}$ immediately following $u$ in $\mathrm{cyc}_X$ and merge $(u, \varnothing, v)$ into a single element $w = u + v$. Conditional on $v$, the $r - 1$ elements $X_{\mathrm{merged}} = \{w\} \cup (X_{\mathrm{rest}} \setminus \{v\})$ are in uniform cyclic order, and $\tilde{Y}$ ($r - 1$ words) is assigned independently and uniformly to the $r - 1$ gaps of $X_{\mathrm{merged}}$. Mark every $x \in M_{\mathrm{rest}} \setminus \{v\}$, and mark $w$ iff $v \in M_{\mathrm{rest}}$ (always $m$ marks). Because $u \ne x_{r-1}$, we have $v \ne x_0$; whether $v = x_{r-1}$ or $v \ne x_{r-1}$, pairing each element of $X_{\mathrm{merged}}$ with the word of $\tilde{Y}$ immediately **before** it produces $r - 1 \ge 2$ zero-sum blocks in uniform cyclic order whose unique minimum is the start of $y_{\mathrm{win}}$, flanked by two marks. By [marked-maximum-gap-swap.md](2026-12-02-marked-maximum-gap-swap.md) §1, this has probability at most $(m-1)_+/(r-2)$.

Summing the two subevents gives $\sum_{p=1}^{r-2} q_p^{\mathrm{Arc\,1}} \le \frac{(m-1)_+}{r-1} + \frac{(m-1)_+}{r-2} \le \frac{2(m-1)_+}{r-2}$. QED.

## 2. Unconditional Alternating-Walk Supporting Chord Theorem

**Theorem 1 (Unconditional Alternating-Walk Supporting Chord Bound).** *Let* $s$ *be a general-position closed list of length* $n$*, with core* $C$ *of size* $k \ge 4$ *and tail* $T = \{1, \dots, n\} \setminus C$ *in an open semicircle* $I_{\mathrm{tail}}$*. Let* $\mathcal{W}$ *be any unordered multiset of* $k$ *tagged tail gap words with* $e \ge 1$ *empties, and fix any* $u \in C$*. For every nonzero linear functional* $\phi : \mathbb{R}^2 \to \mathbb{R}$ *satisfying* $\phi(v) \le 0$ *for all* $v \in T$*, put* $d_\phi(C) = \#\{c \in C : \phi(c) > 0\}$*. Then*

$$
\Pr\bigl(\text{the full } n\text{-step polygon is simple} \mid \mathcal{W}, E_u^{\mathrm{empty}}\bigr) \le \frac{(6 + 16 H_{k-2})\, d_\phi(C)}{k - 1}. \tag{1}
$$


*In particular, setting* $d_{\mathrm{core}}^*(C, T) = \min_{\phi \ne 0,\, \phi \le 0 \text{ on } T} d_\phi(C)$*,*

$$
\Pr\bigl(\text{the full } n\text{-step polygon is simple} \mid \mathcal{W}, E_u^{\mathrm{empty}}\bigr) \le \frac{(6 + 16 H_{k-2})\, d_{\mathrm{core}}^*(C, T)}{k - 1}. \tag{2}
$$

*Proof.* Write $M = \{c \in C : \phi(c) > 0\}$, so $|M| = d_\phi := d_\phi(C)$ (note $d_\phi \ge 1$ since $s$ is closed and in general position). Because $\phi(v) \le 0$ for every tail step $v \in T$, the set of all steps of $s$ with $\phi > 0$ is precisely $M \subset C$.

On any simple realization of the full $n$-step polygon $P$, the trunk hull lemma ([marked-maximum-gap-swap.md](2026-12-02-marked-maximum-gap-swap.md) §2) yields a strictly supporting convex-hull chord $[w_1, w_2]$ of $\operatorname{conv}(P)$ whose outgoing step at $w_1$ is some $c^{(1)} \in M$ and whose incoming step at $w_2$ is some $c^{(2)} \in M$. Let $a, b \in \{0, 1, \dots, k - 1\}$ be the core-cycle slots of $c^{(1)}$ and $c^{(2)}$ (with $u$ fixed at slot $0$ and $\varnothing$ at gap $0$). The chord splits $P$ into:

* **Arc 1** (from $w_1$ to $w_2$): $r$ core labels starting with $c^{(1)} \in M$ and ending with $c^{(2)} \in M$, alternating with $r - 1$ intervening words;

* **Arc 2** (from $w_2$ back to $w_1$): $s = k - r$ core labels alternating with $s + 1$ words.

Let $S_C \subset C$ and $S_W \subset \mathcal{W}$ be the unordered sets of core labels and words in Arc 1. Conditioning on $(S_C, S_W)$ fixes the chord vector $Z = w_2 - w_1 = \sum_{c \in S_C} c + \sum_{W \in S_W} W \ne 0$ (by general position). Projecting onto a unit normal $n_Z \perp Z$, both Arc 1 and Arc 2 have total projected sum $0$, are conditionally independent given $(S_C, S_W)$, and for each of the two supporting sides ($+$ or $-$) must have all intermediate vertices strictly positive (or strictly negative). Partition all $(a, b) \in \{0, \dots, k-1\}^2$ into four cases:

* **Case 1:** $1 \le a \le b \le k - 1$ **(**$u$ **and** $\varnothing$ **lie in Arc 2).** Put $r = b - a + 1 \in \{1, \dots, k-1\}$ and $s = k - r$. For fixed $r$, as $a$ varies over $\{1, \dots, k-r\}$, $(S_C, S_W)$ has the same uniform distribution over $\binom{C \setminus \{u\}}{r} \times \binom{\mathcal{W} \setminus \{\varnothing\}}{r-1}$, while $u$'s slot $p = k - r - a \in \{0, \dots, s-1\}$ inside Arc 2 sweeps all $s$ positions.

  * For $r = 1$: conditioning on $c^{(1)} \in M \setminus \{u\}$ (probability $\le d_\phi/(k-1)$ for each $a$) and summing the Arc 2 probability over $a \in \{1, \dots, k-1\}$ via Lemma 1.3(1) gives at most $2 d_\phi/(k-1)$ across both sides.

  * For $2 \le r \le k - 1$: conditional on $(S_C, S_W)$, Arc 1 avoids $(u, \varnothing)$ so Lemma 1.2 bounds its probability by $2(m_1 - 1)_+/[r(r-1)]$ (where $m_1 = |S_C \cap M|$), while summing Arc 2 over $a \in \{1, \dots, k-r\}$ gives $\le 1$ by Lemma 1.3(1). Since $\mathbb{E}[(m_1 - 1)_+] \le \mathbb{E}[m_1] \le r d_\phi/(k-1)$, summing over $r = 2, \dots, k-1$ and both sides yields
    

    $$
    2 \sum_{r=2}^{k-1} \frac{2}{r(r-1)} \cdot \frac{r d_\phi}{k-1} = \frac{4 d_\phi H_{k-2}}{k-1}.
    $$

* **Case 2:** $a = 0$ **(**$c^{(1)} = u$**, possible only if** $u \in M$**).** Put $r = b + 1 \in \{1, \dots, k\}$.

  * For $b = 0$ ($r = 1$): $u$ is a strictly supporting edge. Deleting $\varnothing$ leaves $k - 1$ blocks $(c_i, W_{\pi(i)})$ in uniform linear order with zero projected sum onto $n_u$, costing at most $2/(k-1) \le 2 d_\phi/(k-1)$ across both sides by the Cycle Lemma.

  * For $1 \le b \le k - 2$ ($2 \le r \le k - 1$): Arc 2 avoids $(u, \varnothing)$ and has $s = k - r$ core labels and $s + 1$ words in independent uniform linear orders; reversing the roles of $X$ and $Y$ in Lemma 1.1 bounds Arc 2 by $1/(s+1) = 1/(k-r+1)$. In Arc 1, $\Pr(c^{(2)} \in M) \le d_\phi/(k-1)$. Summing over $r = 2, \dots, k-1$ and both sides gives
    

    $$
    2 \sum_{r=2}^{k-1} \frac{d_\phi}{k-1} \cdot \frac{1}{k-r+1} = \frac{2 d_\phi (H_{k-1} - 1)}{k-1} \le \frac{2 d_\phi H_{k-2}}{k-1}.
    $$

  * For $b = k - 1$ ($r = k$): a single pair $(a, b) = (0, k-1)$, where $\Pr(c^{(2)} \in M \setminus \{u\}) \le d_\phi/(k-1)$.

* **Case 3:** $b = 0$**,** $1 \le a \le k - 1$ **(**$c^{(2)} = u$**, possible only if** $u \in M$**).**

  * For $a = 1$ ($r = k$): a single pair $(a, b) = (1, 0)$, where $\Pr(c^{(1)} \in M \setminus \{u\}) \le d_\phi/(k-1)$.

  * For $2 \le a \le k - 1$: Arc 2 starts with $\varnothing$, followed by $s = a - 1$ core labels and $s$ words in independent uniform linear orders. Omitting $\varnothing$ and pairing each core label with its following word yields $s$ zero-sum blocks in uniform linear order, so Arc 2 costs at most $1/(a-1)$ by the Cycle Lemma, while $\Pr(c^{(1)} \in M) \le d_\phi/(k-1)$. Summing over $a = 2, \dots, k-1$ and both sides gives $\frac{2 d_\phi H_{k-2}}{k-1}$.

* **Case 4:** $1 \le b < a \le k - 1$ **(**$u$ **and** $\varnothing$ **lie strictly inside Arc 1).** Put $r = (k - a) + 1 + b \in \{3, \dots, k\}$ and $s = k - r \in \{0, \dots, k-3\}$. For fixed $r$, as $(a, b)$ varies over its $r - 2$ valid pairs, $(S_C, S_W)$ has a fixed uniform distribution with $S_C' = S_C \setminus \{u\} \in \binom{C \setminus \{u\}}{r-1}$, while $u$'s internal slot $p = k - a$ sweeps $\{1, \dots, r-2\}$. Conditional on $(S_C, S_W)$, Arc 2 avoids $(u, \varnothing)$ and costs at most $1/(k - r + 1)$ by Lemma 1.1 (with $X$ and $Y$ swapped), while summing Arc 1 over $p \in \{1, \dots, r-2\}$ costs at most $2(m - 1)_+/(r - 2)$ by Lemma 1.3(2) (where $m = |S_C' \cap M|$). Since $\mathbb{E}[(m - 1)_+] \le \mathbb{E}[m] \le (r-1)d_\phi/(k-1)$, summing over $r = 3, \dots, k$ and both sides gives
  

  $$
  2 \sum_{r=3}^k \frac{2}{r-2} \cdot \frac{(r-1)d_\phi}{k-1} \cdot \frac{1}{k-r+1} = \frac{4 d_\phi}{k-1} \left(H_{k-2} + \frac{2 H_{k-2}}{k-1}\right) \le \frac{8 d_\phi H_{k-2}}{k-1},
  $$

  
  using $k \ge 4$.

Adding all four cases gives $(6 + 16 H_{k-2}) d_\phi / (k - 1)$, proving (1) and (2). QED.

## 3. Sharpened Heavy-Core Count and Half-Plane Concentration

**Theorem 2 (Sharpened Heavy-Core Bound and Subcritical Closure).** *In the setup of Theorem 2 of [non-supporting-exposed-edges.md](2026-12-02-non-supporting-exposed-edges.md) with* $H = k^{1-\varepsilon}$ *(*$\varepsilon \in (0, 1/2)$*,* $\alpha \in (0, \varepsilon/384)$*) and retained word multisets (*$e = O(n^{2\alpha})$*,* $D \le 16\ln n$*):*

1. *(Logarithmic-only heavy-core count.)* *For all sufficiently large* $n$*,*
   

   $$
   |H_{\mathrm{core}}| \le \frac{2 k D}{H} = 2 k^{\varepsilon} D = O\bigl(n^{\varepsilon/2 + \varepsilon\alpha} \ln n\bigr). \tag{3}
   $$

2. *(Complete heavy-core closure below critical depth.)* *If* $d_{\mathrm{core}}^*(C, T) \le n^{1/2 - \delta_0}$ *for any constant* $\delta_0 > 0$ *(in particular, whenever the closed Tukey depth satisfies* $d \le n^{1/2 - \delta_0}$*), then for every* $u \in H_{\mathrm{core}}$*,*
   

   $$
   \Pr\bigl(\text{simple} \mid \mathcal{W}, E_u^{\mathrm{empty}}\bigr) \le C_1 k^{-\delta_0} \ln k,
   $$

   
   *so choosing* $\varepsilon = \delta_0/2$ *and* $\alpha = \delta_0/1000$ *closes both the light-light and heavy-core protected-corner contributions with bound* $O(n^{-1/2 - \delta_0/256})$*.*

3. *(Critical-depth cancellation of* $n^\alpha$*.)* *For arbitrary lists surviving the triple bound (*$d = O(\sqrt{n\ln n})$*), summing Theorem 1 over all* $u \in H_{\mathrm{core}}$ *gives*
   

   $$
   \sum_{u \in H_{\mathrm{core}}} \Pr\bigl(\text{simple and } E_u^{\mathrm{empty}} \mid \mathcal{W}\bigr) \le |H_{\mathrm{core}}| \cdot \frac{e}{k} \cdot \frac{(6 + 16 H_{k-2}) d}{k - 1} = O\bigl(n^{-1/2 + \varepsilon/2 + \varepsilon\alpha} (\ln n)^{5/2}\bigr). \tag{4}
   $$

*Proof.*
**Part 1.** Every $u \in H_{\mathrm{core}}$ satisfies $W_u^{\mathrm{ne}} > H - e \ge H/2$ for large $n$ (since $e = O(n^{2\alpha}) = o(k^{1-\varepsilon})$). Summing over all $u \in C$,

$$
\sum_{u \in C} W_u^{\mathrm{ne}} = 2 M^{\mathrm{ne}} \le \frac{2}{k} \cdot D \binom{k}{2} = (k - 1) D < k D,
$$


because $D \binom{k}{2}$ counts all triples $(W, c_i, c_j)$ with $W \in \mathcal{W}^{\mathrm{ne}}$ and $-W \in [0, c_i] + [0, c_j]$. Hence $|H_{\mathrm{core}}| \le \frac{kD}{H/2} = 2 k^\varepsilon D$. Since $k \asymp n^{1/2+\alpha}$ and $D \le 16\ln n$, this yields (3).

**Parts 2 and 3.** Substitute (2) into $\sum_{u \in H_{\mathrm{core}}} \Pr(E_u^{\mathrm{empty}} \mid \mathcal{W}) = |H_{\mathrm{core}}| e / k$. When $d_{\mathrm{core}}^*(C, T) \le n^{1/2-\delta_0}$, (2) gives $O(n^{-\delta_0 - \alpha}\ln n) = O(k^{-\delta_0}\ln k)$ (independent of $\alpha$), matching Theorem 2(2) of [non-supporting-exposed-edges.md](2026-12-02-non-supporting-exposed-edges.md). At critical depth $d = O(\sqrt{n\ln n})$, using $e = O(k^2/n)$ gives $(e/k)(d \ln k / (k-1)) = O(d \ln n / n) = O((\ln n)^{3/2}/\sqrt{n})$; multiplying by (3) proves (4). QED.

**Theorem 3 (Heavy-Hub Half-Plane Concentration via Coverage).** *Let* $u \in H_{\mathrm{core}}$ *(*$W_u^{\mathrm{ne}} \ge k^{1-\varepsilon}/2$*) on a retained word multiset (*$D \le 16\ln n$*). Then there exists a subset* $\mathcal{B}' \subset \mathcal{W}^{\mathrm{ne}}$ *of size* $|\mathcal{B}'| \ge \frac{1}{8} k^{1-\varepsilon}$ *such that for every* $W \in \mathcal{B}'$*:*

1. $-W \in (0, u) + (0, c_j)$ *for at least* $\frac{1}{4}k^{1-\varepsilon}$ *core labels* $c_j \in C \setminus \{u\}$*;*

2. *there exists a nonzero linear functional* $\phi_W : \mathbb{R}^2 \to \mathbb{R}$ *such that*
   

   $$
   \#\bigl\{c \in C : \phi_W(c) > \phi_W(-W)\bigr\} \le 12 k^{\frac{1+\varepsilon}{2}} \sqrt{\ln n}. \tag{5}
   $$

   
   *Consequently, if any* $W \in \mathcal{B}'$ *admits such a* $\phi_W$ *with* $\phi_W \le 0$ *on* $T$ *and* $\phi_W(-W) \le 0$*, then Theorem 1 gives*
   

   $$
   \Pr\bigl(\text{simple} \mid \mathcal{W}, E_u^{\mathrm{empty}}\bigr) = O\bigl(k^{-(1-\varepsilon)/2} (\ln n)^{3/2}\bigr),
   $$

   
   *closing the heavy-core case with* $\beta = (1-\varepsilon)/2$*.*

*Proof.* Let $h_u(W) = \#\{c_j \in C \setminus \{u\} : (u, c_j) \text{ protected and } -W \in (0, u) + (0, c_j)\} \le k$. Since $\sum_{W \in \mathcal{W}^{\mathrm{ne}}} h_u(W) = k W_u^{\mathrm{ne}} \ge \frac{1}{2}k^{2-\varepsilon}$, the set $\mathcal{B} = \{W \in \mathcal{W}^{\mathrm{ne}} : h_u(W) \ge \frac{1}{4}k^{1-\varepsilon}\}$ satisfies $|\mathcal{B}| \cdot k + k \cdot \frac{1}{4}k^{1-\varepsilon} \ge \frac{1}{2}k^{2-\varepsilon}$, hence $|\mathcal{B}| \ge \frac{1}{4}k^{1-\varepsilon}$.

Since $\sum_{W \in \mathcal{B}} q(W) \le D \le 16\ln n$, Markov's inequality yields a subset $\mathcal{B}' \subset \mathcal{B}$ of size $|\mathcal{B}'| \ge |\mathcal{B}|/2 \ge \frac{1}{8}k^{1-\varepsilon}$ on which

$$
q(W) \le \frac{2D}{|\mathcal{B}|} \le \frac{128 \ln n}{k^{1-\varepsilon}}, \qquad q(W)\binom{k}{2} \le 64 k^{1+\varepsilon} \ln n.
$$


Fix any $W \in \mathcal{B}'$ and put $p = -W \ne 0$. By the coverage count of [lacunary-crossings.md](2026-12-02-lacunary-crossings.md) §1 (if every open half-plane through $p$ contains at least $h$ core endpoints $c \in C$, then $p \in \operatorname{conv}(0, c_i, c_j) \subset [0, c_i] + [0, c_j]$ for at least $h(h+1)/2$ unordered core pairs), we must have $h(h+1)/2 \le 64 k^{1+\varepsilon}\ln n$, so $h \le 12 k^{(1+\varepsilon)/2}\sqrt{\ln n}$. Thus there exists a nonzero linear functional $\phi_W$ with at most $12 k^{(1+\varepsilon)/2}\sqrt{\ln n}$ core endpoints in $\{\phi_W(c) > \phi_W(-W)\}$, proving (5). If $\phi_W \le 0$ on $T$ and $\phi_W(-W) \le 0$, then $d_{\phi_W}(C) \le 12 k^{(1+\varepsilon)/2}\sqrt{\ln n}$, and Theorem 1 gives the stated bound. QED.

## 4. Obstructions to Naive Block-Level High-Depth and Open-Chain Proofs

Before attempting to close the remaining $\varepsilon/2$ gap at critical depth ($d_{\mathrm{core}}^*(C, T) = n^{1/2-o(1)}$ and $\phi_W(-W) > 0$), we record two sharp obstructions ruling out naive adaptations of `Rwd.HighDepth` or open-chain crossing tests on the $k - 1$ blocks.

**Theorem 4 (Block-Triple and Open-Chain Simplicity Obstructions).**

1. *(3-Block Bad-Triple Obstruction.)* *There exist three 2-segment blocks* $B_j = (c_j, W_j)$ *(*$j \in \{0, 1, 2\}$*) with all tail words* $W_j$ *inside the narrow* $3^\circ$ *cone* $\{x < 0,\, |y/x| < 0.05\}$ *such that the contracted displacements* $b_j = c_j + W_j$ *strictly positively span* $\mathbb{R}^2$*, yet all* $3! = 6$ *consecutive concatenations of* $(B_0, B_1, B_2)$ *are strictly simple (zero crossings and zero collinearities).*

2. *(Canonical Heavy-Hub Open-Chain Simplicity Obstruction.)* *For every sufficiently large* $k$ *divisible by* $4$ *and every sufficiently small* $\delta > 0$*, there exists a general-position closed list with core* $C$ *of size* $k$*, tail* $T$ *in* $\{x < 0,\, |y/x| \le 0.06\}$*, word multiset* $\mathcal{W}$ *with* $e = 1$*,* $D \le 1$*, heavy label* $u \in C$ *with* $W_u^{\mathrm{ne}} \ge k/16$*, and* $d_{\mathrm{core}}^*(C, T) \ge k/4$*, such that conditional on* $\mathcal{W}$ *and* $E_u^{\mathrm{empty}}$*, the entire* $(k-1)$*-block open chain* $Q = (c_{\sigma(1)}, W_{\tau(1)}, \dots, c_{\sigma(k-1)}, W_{\tau(k-1)})$ *excluding* $u$ *is **deterministically simple with probability*** $1$*.*

*Proof.*
**Part 1.** Take the exact integer vectors:

* $B_0$: $c_0 = (19, 6)$, $W_0 = (-34, 0)$, $b_0 = (-15, 6)$;

* $B_1$: $c_1 = (396, 96)$, $W_1 = (-391, -1)$, $b_1 = (5, 95)$;

* $B_2$: $c_2 = (3711, 33)$, $W_2 = (-3684, -172)$, $b_2 = (27, -139)$.

All three tail slopes lie in $[0, 0.047] \subset (-0.05, 0.05)$. The pairwise determinants are $\det(b_0, b_1) = -1455 < 0$, $\det(b_1, b_2) = -3260 < 0$, and $\det(b_2, b_0) = -1923 < 0$, so $(b_0, b_1, b_2)$ strictly positively spans $\mathbb{R}^2$. Direct orientation-determinant verification across all $6$ permutations of $(B_0, B_1, B_2)$ confirms that every non-adjacent pair of the $6$ segments has zero intersections and zero collinear endpoint triples (geometrically, each block is a rightward hairpin at a $10\times$ larger scale than the previous one, so the elbows step around one another).

**Part 2.** Put $m_0 = k/4$ and let $\delta > 0$ be small ($\delta < 10^{-6}/k$). Define the unperturbed core $C \setminus \{u\}$ and $k - 1$ nonempty single-step tail words $\mathcal{W}'$ by:

* $C^+$: $m_0$ steps $(1, 1)$;

* $C^- \setminus \{u\}$: $m_0 - 1$ steps $(\delta, -0.005\delta)$;

* $C_{\mathrm{low}}$: $m_0$ steps $(-\delta, 0.3\delta)$;

* $C_{\mathrm{high}}$: $m_0$ steps $(-\delta, -0.005\delta)$;

* $\mathcal{W}'$: $m_0$ words $(-1, 0.05)$ and $3m_0 - 1$ words $(-\delta, 0.05\delta)$.

Close the list with $u = -\sum_{c \in C \setminus \{u\}} c - \sum_{W \in \mathcal{W}'} W = (O(k\delta),\, -1.05 m_0 + O(k\delta))$ and one empty word $\varnothing$ in $\mathcal{W}$ (placed after $u$ on $E_u^{\mathrm{empty}}$). Then:

* Every pair $(u, c^+)$ with $c^+ \in C^+$ is protected and captures every big word $W = (-1, 0.05)$ (since $-W = (1, -0.05) = \lambda u + \mu c^+$ with $\mu \approx 1 - O(k^{-1}) \in (0, 1)$ and $\lambda \approx 1/m_0 \in (0, 1)$), so $W_u^{\mathrm{ne}} \ge m_0^2/k = k/16$.

* No pair of $C \setminus \{u\}$ captures any big word $W = (-1, 0.05)$ (the only other positive-$x$ steps have length $O(\delta) \ll 1$), and zero pairs of $C \setminus \{u\}$ capture any tiny word $W_{\mathrm{tiny}} = (-\delta, 0.05\delta)$ either: since $C^- \setminus \{u\}$ has $y = -0.005\delta$, solving $-W_{\mathrm{tiny}} = (\delta, -0.05\delta) = \lambda c^- + \mu c^+$ with $\mu > 0$ gives $\lambda(0.005\delta) - \mu y(c^+) = 0.05\delta \implies \lambda \ge 10 > 1$. Thus $D \le 2 W_u^{\mathrm{ne}}/(k-1) \le 1$.

* Every nonzero $\phi \le 0$ on $T$ has $d_\phi(C) \ge m_0 = k/4$, so $d_{\mathrm{core}}^*(C, T) \ge k/4$.

Finally, for **every** $(\sigma, \tau) \in S_{k-1} \times S_{k-1}$, trace the open chain $Q$:

* Every block $B_j = (c_j, W_{\pi(j)})$ has $y(c_j) \ge -0.005\delta$ and $y(W_{\pi(j)}) \ge +0.05\delta$, so the block-boundary heights satisfy $y(p_{j+1}) - y(p_j) \ge 0.045\delta$.

* Each block $B_j$ lies in the horizontal strip $[y(p_j) - 0.005\delta,\, y(p_{j+1})]$, which is strictly disjoint from all blocks $B_i$ with $|i - j| \ge 2$.

* For adjacent blocks $B_{j-1}$ and $B_j$, the only $y$-overlap occurs when $c_j \in C^- \cup C_{\mathrm{high}}$ ($y(c_j) = -0.005\delta$). If $c_j \in C_{\mathrm{high}}$, both $W_{\pi(j-1)}$ and $c_j$ move strictly left ($x$ decreasing), meeting only at $p_j$. If $c_j \in C^-$, $W_{\pi(j-1)}$ approaches $p_j$ from the right-below with slope $-0.05$ (lying in $x \ge x(p_j)$ and $y \le y(p_j)$), $c_j = (\delta, -0.005\delta)$ leaves $p_j$ strictly above $W_{\pi(j-1)}$ to $q_j = p_j + (\delta, -0.005\delta)$, and $W_{\pi(j)}$ leaves $q_j$ leftward with slope $-0.05$, reaching $y(p_j) + 0.045\delta > y(p_j)$ at $x = x(p_j)$ and staying strictly in $x < x(p_j)$ thereafter.

Hence $Q$ has zero self-intersections for every $(\sigma, \tau)$. All strict inequalities persist under a sufficiently small generic closed perturbation. QED.

## 5. Exact Remaining Open Problem

Combining Theorem 2 and Theorem 3 leaves a single sharply localized bottleneck to close the heavy-core case unconditionally:

* **Critical-depth scale-aware suppression:** In the regime $d_{\mathrm{core}}^*(C, T) = n^{1/2 - o(1)}$ where every $W \in \mathcal{B}'$ has coverage witness $\phi_W$ satisfying $\phi_W(-W) > 0$ (as in the canonical heavy hub of Theorem 4(2), where tiny core steps artificially inflate $d_{\mathrm{core}}^*(C, T)$ while the full closed polygon still has simple probability $O(1/k)$), prove an $\alpha$-independent polynomial bound $\Pr(\text{simple} \mid \mathcal{W}, E_u^{\mathrm{empty}}) \le C_0 k^{-\beta}$ (for any $\beta > 0$). By Theorem 4, any such proof must combine global closure (as in Theorem 1) with scale-aware compression of tiny core steps (e.g., lifting Theorem 1 to a supporting-chord bound that ignores steps below a threshold $\delta_W \ll |W|$).