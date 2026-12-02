Status: PROVED-INFORMAL (Gemini 4 Neon, audited & tightened).

# 2D Minimax Spitzer Identity, Half-Space Persistence, and Complete Closure of the J_0 Case

**Summary.** We prove an exact finite 2D minimax generalization of Spitzer's
identity (Theorem 1) via an elementary bijection on \(S_r\), deduce an
unconditional 2D half-space persistence bound \(\Pr(\mathcal{P}) \le
25(1 + z)^{-1/48}\) for arbitrary multiscale word perturbations (Theorem 2),
and combine it with the \(I\)-arc convex-hull sweep of
[non-supporting-exposed-edges.md](2026-12-02-non-supporting-exposed-edges.md)
to **completely close the \(J_0\) exceptional set** in
[exposed-corner-reduction.md](2026-12-02-exposed-corner-reduction.md)
(Theorem 3). For any \(\varepsilon \in (0, 1/2)\) and \(\alpha \in (0, \varepsilon/576)\),
apart from \(O(n^{-1/2 - \varepsilon/192})\), every simple polygon in the
low-triple regime now has an exposed **protected core pair** on the \(I\)-arc
of \(\partial\operatorname{conv}(P)\) with an incident **non-supporting heavy
core label** (for threshold \(H = k^{1-\varepsilon}\), giving
\(|H_{\mathrm{core}}| = O(n^{\varepsilon/2 + 3\alpha})\)). Hence **any**
polynomial suppression \(O(k^{-\beta})\) (\(\beta > 0\)) on a single heavy
core label closes the unconditional \(1/\sqrt{n}\) barrier completely. Every
proof is elementary and formalizable without the Jordan Curve Theorem.

---

## 1. Exact 2D Minimax Spitzer Identity

For deterministic vectors \(v_1, \dots, v_r \in \mathbb{R}^2\) with
\(v_i = (x_i, y_i)\), write \(f_\theta(x, y) = \theta x + (1 - \theta) y\)
for \(\theta \in [0, 1]\). For a permutation \(\pi \in S_r\), form the
partial sums \(S_0(\pi) = (0, 0)\) and
\(S_m(\pi) = (X_m(\pi), Y_m(\pi)) = \sum_{s=1}^m v_{\pi(s)}\)
(\(m = 1, \dots, r\)), and define
\[
  M(\pi) := \min_{\theta \in [0, 1]} \max_{0 \le m \le r} f_\theta(S_m(\pi)).
\]
For a permutation \(\sigma \in S_r\) written in disjoint cycle notation, let
\(V_C = (X_C, Y_C) = \sum_{t \in C} v_t\) be the sum over cycle \(C\), and
define
\[
  N(\sigma) := \min_{\theta \in [0, 1]}
               \sum_{\text{cycles } C \text{ of } \sigma}
               \max\big(0,\ f_\theta(V_C)\big).
\]

**Theorem 1 (2D Minimax Spitzer Identity).** *For every \(r \ge 1\) and every
tuple \((v_1, \dots, v_r) \in (\mathbb{R}^2)^r\), the finite multisets
\(\{M(\pi) : \pi \in S_r\}\) and \(\{N(\sigma) : \sigma \in S_r\}\) are
identical. In particular, for a uniform random permutation \(\pi \in S_r\),
\(M(\pi) \stackrel{d}{=} N(\pi)\).*

*Proof.*
**Step 1: Reduction to generic tuples.** For each fixed \(\pi \in S_r\), the
function \((v_1, \dots, v_r) \mapsto \max_{0 \le m \le r} f_\theta(S_m(\pi))\)
is continuous uniformly in \(\theta \in [0, 1]\), so \(M(\pi)\) is a continuous
function of \((v_1, \dots, v_r) \in (\mathbb{R}^2)^r\). Likewise \(N(\sigma)\)
is continuous in \((v_1, \dots, v_r)\). Consequently, the sorted \(r!\)-tuples
of \(\{M(\pi)\}\) and \(\{N(\sigma)\}\) depend continuously on
\((v_1, \dots, v_r)\), so it suffices to prove the identity on a dense open
set of generic tuples \((v_1, \dots, v_r) \in (\mathbb{R}^2)^r\).

Write \(V_A = (X_A, Y_A) = \sum_{i \in A} v_i\) for \(A \subseteq \{1, \dots, r\}\).
We impose the following finitely many algebraic non-degeneracy conditions:
- **(G1)** For every nonempty \(A\), \(X_A \ne 0\), \(Y_A \ne 0\), and
  \(X_A \ne Y_A\).
- **(G2)** For any two distinct nonempty \(A \ne B\),
  \(X_A / |A| \ne X_B / |B|\) and \(Y_A / |A| \ne Y_B / |B|\).
- **(G3)** For any pair of subsets \(A \subsetneq B\) (possibly
  \(A = \emptyset\)), whenever
  \(\theta_{A, B} := \frac{Y_B - Y_A}{(X_A - Y_A) - (X_B - Y_B)} \in (0, 1)\)
  (equivalently, \(f_{\theta_{A, B}}(V_B - V_A) = 0\)):
  1. For every \(C \notin \{A, B\}\),
     \(f_{\theta_{A, B}}(V_C) \ne f_{\theta_{A, B}}(V_A)\);
  2. For every nonempty \(D \ne B \setminus A\),
     \(f_{\theta_{A, B}}(V_D) \ne 0\);
  3. For every two disjoint nonempty subsets \(D_1, D_2\) (neither equal to
     \(B \setminus A\)),
     \(f_{\theta_{A, B}}(V_{D_1}) / |D_1| \ne f_{\theta_{A, B}}(V_{D_2}) / |D_2|\);
  4. For every proper nonempty \(E \subsetneq D\) where \(D\) is any nonempty
     subset, \(f_{\theta_{A, B}}(V_E) / |E| \ne f_{\theta_{A, B}}(V_D) / |D|\).

Each forbidden equality in (G1)--(G3) is the vanishing of a nonzero polynomial
in the \(2r\) coordinates of \((v_1, \dots, v_r)\):
- In (G3.1), \(f_{\theta_{A, B}}(V_C) = f_{\theta_{A, B}}(V_A)\) is
  equivalent to \(\det(V_B - V_A, V_C - V_A) = 0\). As linear forms in
  \((v_1, \dots, v_r)\), \(V_B - V_A\) and \(V_C - V_A\) are linearly dependent
  only if \(\mathbf{1}_B - \mathbf{1}_A\) and \(\mathbf{1}_C - \mathbf{1}_A\)
  are proportional; since \(A \subsetneq B\), \(\mathbf{1}_B - \mathbf{1}_A \in \{0, 1\}^r\)
  is nonzero and nonnegative, so \(\mathbf{1}_C - \mathbf{1}_A = \lambda(\mathbf{1}_B - \mathbf{1}_A)\)
  forces \(\lambda \in \{0, 1\}\) (entries of \(\mathbf{1}_C - \mathbf{1}_A\)
  lie in \(\{-1, 0, 1\}\), and \(\lambda = -1\) would require
  \(B \setminus A \subseteq A\), impossible), giving \(C = A\) or \(C = B\).
- In (G3.2), \(\det(V_B - V_A, V_D) = 0\) is nonzero for \(D \ne B \setminus A\)
  because \(\mathbf{1}_D \in \{0, 1\}^r\) is proportional to
  \(\mathbf{1}_{B \setminus A} \in \{0, 1\}^r\) only when \(D = B \setminus A\).
- In (G3.3), \(\det(V_B - V_A, V_{D_1}/|D_1| - V_{D_2}/|D_2|) = 0\) is nonzero
  because \(D_1 \cap D_2 = \emptyset\) implies that
  \(\mathbf{1}_{D_1}/|D_1| - \mathbf{1}_{D_2}/|D_2|\) has both strictly
  positive and strictly negative coordinates, whereas
  \(\mathbf{1}_{B \setminus A} \ge 0\).
- In (G3.4), \(\det(V_B - V_A, V_E/|E| - V_D/|D|) = 0\) is nonzero because
  \(\mathbf{1}_E/|E| - \mathbf{1}_D/|D|\) is positive on \(E\) and negative on
  \(D \setminus E \ne \emptyset\), whereas \(\mathbf{1}_{B \setminus A} \ge 0\).

Hence the generic set satisfying (G1)--(G3) is dense and open in
\((\mathbb{R}^2)^r\).

**Step 2: Construction of the map \(\Psi : S_r \to S_r\).** Fix a generic tuple
satisfying (G1)--(G3) and any \(\pi \in S_r\). Put
\(g(\theta) := \max_{0 \le m \le r} f_\theta(S_m(\pi))\), a piecewise-linear
convex function on \([0, 1]\) with minimum \(M(\pi) \ge 0\) (since
\(f_\theta(S_0) = 0\)). Let \(\theta^* = \theta^*(\pi) \in [0, 1]\) be the
**leftmost** minimizer of \(g(\theta)\) on \([0, 1]\).

Define the 1D step values \(a_i := f_{\theta^*}(v_i)\) (\(i = 1, \dots, r\)).
Form the upper concave hull of the 2D polygonal path
\(\{(m, \sum_{s=1}^m a_{\pi(s)}) : m = 0, 1, \dots, r\}\), with hull vertex
indices \(0 = i_0 < i_1 < \dots < i_q = r\) (keeping only extreme vertices of
the upper concave hull, so consecutive face slopes strictly decrease). Define
\(\sigma = \Psi(\pi) \in S_r\) as the permutation whose disjoint cycles are
the cyclic blocks \(C_j = (\pi(i_{j-1} + 1), \dots, \pi(i_j))\) for
\(j = 1, \dots, q\).

**Step 3: Verification of \(N(\sigma) = M(\pi)\) and \(\theta^*(\sigma) = \theta^*(\pi)\).**
Put \(h(\theta) := \sum_{j=1}^q \max(0, f_\theta(V_{C_j}))\), a
piecewise-linear convex function on \([0, 1]\). By construction of the upper
concave hull, the cycle means \(f_{\theta^*}(V_{C_j}) / |C_j|\) strictly
decrease with \(j\), and the peak height of the hull equals
\(\max_{0 \le m \le r} f_{\theta^*}(S_m(\pi)) = M(\pi)\). We check the three
exhaustive cases for \((\theta^*, M(\pi))\):

- **Case A: \(\theta^* \in (0, 1)\) and \(M(\pi) > 0\).** Since \(\theta^*\)
  is an interior minimizer of \(g(\theta)\), the maximum \(M(\pi)\) at
  \(\theta^*\) must be attained at two indices \(1 \le m_1 < m_2 \le r\)
  (neither can be \(0\) because \(M(\pi) > 0\)) whose slopes
  \(X_{m_1} - Y_{m_1}\) and \(X_{m_2} - Y_{m_2}\) have opposite signs (nonzero
  by (G1)). By (G3.1) applied to \(A = \{\pi(1), \dots, \pi(m_1)\}\) and
  \(B = \{\pi(1), \dots, \pi(m_2)\}\), no third vertex \(S_m\) attains
  \(M(\pi)\) at \(\theta^*\). Hence the upper concave hull has strictly
  positive-slope faces from \(0\) to \(m_1\) (whose cycle sums total
  \(S_{m_1}\)), one horizontal (slope-\(0\)) face from \(m_1\) to \(m_2\)
  forming a cycle \(C_0\) with \(V_{C_0} = S_{m_2} - S_{m_1}\) and
  \(f_{\theta^*}(V_{C_0}) = 0\), and strictly negative-slope faces from
  \(m_2\) to \(r\). By (G3.2), \(f_{\theta^*}(V_C) \ne 0\) for all cycles
  \(C \ne C_0\). Thus \(h(\theta^*) = f_{\theta^*}(S_{m_1}) = M(\pi)\).
  For \(\theta\) sufficiently close to \(\theta^*\), \(h(\theta)\) equals
  \(f_\theta(S_{m_1})\) on the side where \(f_\theta(V_{C_0}) < 0\) and
  \(f_\theta(S_{m_1} + V_{C_0}) = f_\theta(S_{m_2})\) on the side where
  \(f_\theta(V_{C_0}) > 0\). Since
  \(X_{C_0} - Y_{C_0} = (X_{m_2} - Y_{m_2}) - (X_{m_1} - Y_{m_1})\):
  - if \(X_{m_1} - Y_{m_1} < 0 < X_{m_2} - Y_{m_2}\), then
    \(X_{C_0} - Y_{C_0} > 0\), so \(h'(\theta^*-) = X_{m_1} - Y_{m_1} < 0\)
    and \(h'(\theta^*+) = X_{m_2} - Y_{m_2} > 0\);
  - if \(X_{m_2} - Y_{m_2} < 0 < X_{m_1} - Y_{m_1}\), then
    \(X_{C_0} - Y_{C_0} < 0\), so \(h'(\theta^*-) = X_{m_2} - Y_{m_2} < 0\)
    and \(h'(\theta^*+) = X_{m_1} - Y_{m_1} > 0\).
  In both subcases, \(\theta^*\) is the unique global minimizer of \(h(\theta)\)
  on \([0, 1]\), and \(N(\sigma) = h(\theta^*) = M(\pi)\).

- **Case B: \(\theta^* \in \{0, 1\}\) and \(M(\pi) > 0\).** Suppose
  \(\theta^* = 0\) (the case \(\theta^* = 1\) is symmetric). By (G1)--(G2),
  the maximum \(M(\pi) > 0\) of \(Y_m\) is attained at a unique index
  \(m_1 \in \{1, \dots, r\}\), and no cycle has \(Y_C = 0\). Minimality of
  \(g\) at \(0\) gives \(g'(0+) = X_{m_1} - Y_{m_1} > 0\) (nonzero by (G1)).
  The positive-slope cycles of \(\sigma\) sum to \(S_{m_1}\), so
  \(h(0) = Y_{m_1} = M(\pi)\) and \(h'(0+) = X_{m_1} - Y_{m_1} > 0\). By
  convexity, \(0\) is the unique global minimizer of \(h\) on \([0, 1]\), and
  \(N(\sigma) = M(\pi)\).

- **Case C: \(M(\pi) = 0\).** If \(\theta^* = 0\), then \(Y_m \le 0\) for all
  \(m\), so every cycle of \(\sigma\) has \(Y_C < 0\) (by (G1)), giving
  \(h(0) = 0\) and leftmost minimizer \(0\). Note that \(\theta^* = 1\)
  cannot occur under (G1), since leftmost minimality would force some
  \(m_2 \ge 1\) to satisfy \(X_{m_2} = 0\). If \(\theta^* \in (0, 1)\), then
  leftmost minimality implies \(g(\theta) > 0\) for \(\theta < \theta^*\), so
  there is a vertex \(S_{m_2}\) (\(m_2 \ge 1\)) with \(f_{\theta^*}(S_{m_2}) = 0\)
  and \(X_{m_2} - Y_{m_2} < 0\). By (G3.1) with \(A = \emptyset\),
  \(B = \{\pi(1), \dots, \pi(m_2)\}\), no other \(S_m\) (\(m \notin \{0, m_2\}\))
  has \(f_{\theta^*}(S_m) = 0\). Hence the upper concave hull starts with one
  horizontal face from \(0\) to \(m_2\) (cycle \(C_0\) with \(V_{C_0} = S_{m_2}\),
  \(f_{\theta^*}(V_{C_0}) = 0\), \(X_{C_0} - Y_{C_0} < 0\)), followed by
  strictly negative-slope faces (\(f_{\theta^*}(V_C) < 0\)). Thus
  \(h(\theta^*) = 0\) and \(h(\theta) \ge f_\theta(V_{C_0}) > 0\) for
  \(\theta < \theta^*\), so \(\theta^*\) is again the leftmost minimizer of
  \(h\) on \([0, 1]\), and \(N(\sigma) = 0 = M(\pi)\).

**Step 4: Injectivity (hence bijectivity) of \(\Psi\).** Given
\(\sigma = \Psi(\pi)\), Step 3 uniquely recovers \(\theta^* = \theta^*(\pi)\)
as the leftmost minimizer of \(h(\theta)\) on \([0, 1]\), and hence recovers
\(a_i = f_{\theta^*}(v_i)\) for all \(i\). By (G2) (when \(\theta^* \in \{0, 1\}\))
and (G3.3) (when \(\theta^* \in (0, 1)\)), all cycle means
\(f_{\theta^*}(V_{C_j}) / |C_j|\) are strictly distinct, uniquely recovering
the order \((C_1, \dots, C_q)\) of the cycles along the upper concave hull.
Within each cycle \(C_j\), every internal vertex of the face lies strictly
below the chord connecting its endpoints (by (G2) or (G3.4) for non-horizontal
faces, and by (G3.1) for the horizontal face \(C_0\)), so the starting element
\(\pi(i_{j-1} + 1)\) is uniquely recovered as the unique cyclic rotation of
\(C_j\) maximizing the detrended \(a\)-bridge
\(s_t - \frac{t}{|C_j|} f_{\theta^*}(V_{C_j})\). Thus \(\Psi\) is injective
on the finite set \(S_r\), hence a bijection preserving \(M(\pi) = N(\Psi(\pi))\).
QED.

---

## 2. 2D Half-Space Persistence

**Theorem 2 (2D Half-Space Persistence).** *Let \(r \ge 1\), and let
\(c_t = (x_t, y_t)\) and \(w_t = (p_t, q_t)\) (\(t = 1, \dots, r\)) be
deterministic vectors in \(\mathbb{R}^2\). Suppose there is a subset
\(G \subseteq \{1, \dots, r\}\) of size \(|G| = z\) such that for every
\(t \in G\), both \(x_t \ge 1/4\) and \(y_t \ge 1/4\) (or both
\(x_t \le -1/4\) and \(y_t \le -1/4\)). Let \(\pi \in S_r\) be uniform and
\(\sigma_t, \tau_t \in \{\pm 1\}\) (\(t = 1, \dots, r\)) be independent fair
signs, independent of \(\pi\). Set*
\[
  (X_m, Y_m) = \sum_{s=1}^m
               \big(\sigma_{\pi(s)} c_{\pi(s)} + \tau_{\pi(s)} w_{\pi(s)}\big)
               \qquad (m = 1, \dots, r),
\]
*and define the persistence event*
\[
  \mathcal{P} := \big\{\exists \theta \in [0, 1] :
                 \forall m \in \{1, \dots, r\},\
                 \theta X_m + (1 - \theta) Y_m \le 2\big\}.
\]
*Then*
\[
  \Pr(\mathcal{P}) \le 25 (1 + z)^{-1/48}. \tag{1}
\]

*Proof.* By symmetry of \(\sigma_t\), we may negate \(c_t\) for any
\(t \in G\) with \(x_t, y_t \le -1/4\) so that \(x_t \ge 1/4\) and
\(y_t \ge 1/4\) for all \(t \in G\). Then for every \(t \in G\) and every
\(\theta \in [0, 1]\),
\[
  \theta x_t + (1 - \theta) y_t \ge \frac{1}{4}. \tag{2}
\]

Since \(S_0 = (0, 0)\) satisfies \(f_\theta(S_0) = 0 \le 2\), we have
\(\mathcal{P} = \{M(\pi) \le 2\}\). Conditioning on all signs
\(\sigma_t, \tau_t\) and applying Theorem 1 to the signed vectors
\(v_t = \sigma_t c_t + \tau_t w_t\) gives
\[
  \Pr(\mathcal{P}) = \Pr_{\sigma_{\mathrm{perm}}, \sigma, \tau}
                     \big(N(\sigma_{\mathrm{perm}}) \le 2\big),
\]
where \(\sigma_{\mathrm{perm}} \in S_r\) is a uniform permutation independent
of \((\sigma_t, \tau_t)\). Because every summand
\(\max(0, f_\theta(V_C))\) in \(N(\sigma_{\mathrm{perm}})\) is nonnegative,
\(N(\sigma_{\mathrm{perm}}) \le 2\) implies
\[
  \exists \theta \in [0, 1] \text{ such that }
  \forall \text{ cycles } C \text{ of } \sigma_{\mathrm{perm}},\quad
  \theta X_C + (1 - \theta) Y_C \le 2. \tag{3}
\]

**Step 1: Fixed-\(\theta\) survival on a long cycle.** Condition on
\(\sigma_{\mathrm{perm}} \in S_r\). Call a cycle \(C\) of
\(\sigma_{\mathrm{perm}}\) **long** if \(|C \cap G| \ge 129\). Let
\(C_1, \dots, C_K\) be the long cycles of \(\sigma_{\mathrm{perm}}\), with
cycle sums \(V_j = (X_j, Y_j) = \sum_{t \in C_j} (\sigma_t c_t + \tau_t w_t)\).
Conditional on \(\sigma_{\mathrm{perm}}\), the random vectors
\(V_1, \dots, V_K\) are mutually independent.

Fix any long cycle \(C_j\) and any deterministic \(\theta \in [0, 1]\). Put
\(S = f_\theta(V_j) = \sum_{t \in C_j} \sigma_t f_\theta(c_t)
+ \sum_{t \in C_j} \tau_t f_\theta(w_t)\). This is a Rademacher sum
\(S = \sum a_i r_i\) with independent fair signs \(r_i \in \{\pm 1\}\). By
(2), its variance satisfies
\[
  V := \mathbb{E}[S^2]
     = \sum_{t \in C_j} \big(f_\theta(c_t)^2 + f_\theta(w_t)^2\big)
     \ge \sum_{t \in C_j \cap G} \left(\frac{1}{4}\right)^2
     \ge \frac{129}{16} > 8 = 2 \cdot 2^2.
\]
Expanding the fourth moment gives
\(\mathbb{E}[S^4] = \sum a_i^4 + 6 \sum_{i < i'} a_i^2 a_{i'}^2 \le 3 V^2\).
By Paley--Zygmund (Cauchy--Schwarz on \(S^2 \mathbf{1}_{S^2 > V/2}\)),
\[
  \Pr(S^2 > V/2) \ge \frac{(V - V/2)^2}{\mathbb{E}[S^4]} \ge \frac{1}{12}.
\]
Since \(S \stackrel{d}{=} -S\) and \(\sqrt{V/2} > 2\), we obtain
\[
  \Pr\big(f_\theta(V_j) \le 2 \mid \sigma_{\mathrm{perm}}\big)
  \le 1 - \frac{1}{2}\Pr(S^2 > V/2)
  \le \frac{23}{24} \tag{4}
\]
for every deterministic \(\theta \in [0, 1]\) and every \(j \in \{1, \dots, K\}\).

**Step 2: Left-endpoint conditioning across all \(\theta \in [0, 1]\).** For
each \(j \in \{1, \dots, K\}\), define the closed interval
\(I_j = \{\theta \in [0, 1] : f_\theta(V_j) \le 2\}\). Event (3) implies
\(\bigcap_{j=1}^K I_j \ne \emptyset\). If \(\bigcap_{j=1}^K I_j\) is nonempty,
it is a nonempty closed subinterval \([a, b] \subseteq [0, 1]\). Its left
endpoint \(a\) must either equal \(0\), or equal the unique root
\(\theta_{j_0} := \frac{2 - Y_{j_0}}{X_{j_0} - Y_{j_0}} \in (0, 1]\) of
\(f_\theta(V_{j_0}) = 2\) for some \(j_0 \in \{1, \dots, K\}\) (with
\(X_{j_0} \ne Y_{j_0}\)).

- For \(a = 0\): independence of \(V_1, \dots, V_K\) and (4) at \(\theta = 0\)
  give
  \[
    \Pr\Big(0 \in \bigcap_{j=1}^K I_j \;\Big|\; \sigma_{\mathrm{perm}}\Big)
    \le \left(\frac{23}{24}\right)^K.
  \]
- For each \(j_0 \in \{1, \dots, K\}\): condition further on \(V_{j_0}\).
  Whenever \(X_{j_0} \ne Y_{j_0}\) and \(\theta_{j_0} \in (0, 1]\), the value
  \(\theta_{j_0}\) is deterministic given \(V_{j_0}\) and independent of
  \(\{V_j : j \ne j_0\}\). Applying (4) to each of the \(K - 1\) independent
  cycles \(j \ne j_0\) yields
  \[
    \Pr\Big(\forall j \ne j_0,\ \theta_{j_0} \in I_j
            \;\Big|\; \sigma_{\mathrm{perm}}, V_{j_0}\Big)
    \le \left(\frac{23}{24}\right)^{K - 1}.
  \]
Taking expectation over \(V_{j_0}\) and a union bound over
\(j_0 \in \{0, 1, \dots, K\}\) gives, for every \(K \ge 0\),
\[
  \Pr\Big(\bigcap_{j=1}^K I_j \ne \emptyset \;\Big|\; \sigma_{\mathrm{perm}}\Big)
  \le (K + 1) \left(\frac{23}{24}\right)^{K - 1}
  \le 20 \left(\frac{23}{24}\right)^{K / 2}. \tag{5}
\]
(Indeed, for \(x \ge 0\) and \(c = \frac{1}{2}\ln(24/23)\),
\((x + 1) e^{-c x} \le \frac{e^c}{c e} < 17.6\), so
\((K + 1)(23/24)^{K/2 - 1} \le \frac{24}{23} \cdot 17.6 < 19 < 20\).)

**Step 3: Expectation over \(\sigma_{\mathrm{perm}}\).** Erase all elements
outside \(G\) from the cycle notation of \(\sigma_{\mathrm{perm}}\). By the
uniform insertion rule for permutations, the induced permutation on \(G\) is
uniform in \(S_z\). Let \(L\) be its total number of cycles and \(J\) its
number of cycles of length at most \(128\), so \(K = L - J\). Put
\(\rho = (23/24)^{1/2}\). By Cauchy--Schwarz,
\[
  \big(\mathbb{E}[\rho^{L - J}]\big)^2
  \le \mathbb{E}[\rho^{2L}] \, \mathbb{E}[\rho^{-2J}]
  = \mathbb{E}\Big[\Big(\frac{23}{24}\Big)^L\Big] \,
    \mathbb{E}\Big[\Big(\frac{24}{23}\Big)^J\Big].
\]
As in [sparse-seams-at-an-extremum.md](2026-12-02-sparse-seams-at-an-extremum.md),
uniform insertion gives
\[
  \mathbb{E}\Big[\Big(\frac{23}{24}\Big)^L\Big]
  = \prod_{i=1}^z \left(1 - \frac{1/24}{i}\right)
  \le \exp\Big(-\frac{1}{24} H_z\Big)
  \le (1 + z)^{-1/24},
\]
and expanding \((1 + u)^J\) with \(u = 1/23\) over chosen labeled cycles of
length at most \(128\) gives
\[
  \mathbb{E}\Big[\Big(\frac{24}{23}\Big)^J\Big]
  \le \exp\Big(\frac{H_{128}}{23}\Big)
  < \exp(0.24) < 1.28.
\]
Taking square roots and combining with (5) yields
\[
  \Pr(\mathcal{P}) \le 20 \sqrt{1.28}\, (1 + z)^{-1/48}
  < 25 (1 + z)^{-1/48}.
\]
(This also holds trivially for \(z = 0\).) QED.

---

## 3. Complete Closure of the J_0 Exceptional Set

We now combine Theorem 1 of
[non-supporting-exposed-edges.md](2026-12-02-non-supporting-exposed-edges.md)
with Theorem 2 to eliminate the \(J_0\) exceptional set unconditionally.

Use the setup of [exposed-corner-reduction.md](2026-12-02-exposed-corner-reduction.md)
and [non-supporting-exposed-edges.md](2026-12-02-non-supporting-exposed-edges.md)
for a general-position closed list \(s\) of length \(n\) in the low-triple
regime (\(B = O(n^2 \ln n)\), \(d = O(\sqrt{n \ln n})\)): fix
\(\varepsilon \in (0, 1/2)\) and \(\alpha \in (0, \varepsilon / 576)\), set
\(t = \lceil n^{1/2 + \alpha} \rceil\), core \(C\) of size
\(k = d + 2t \asymp n^{1/2 + \alpha}\), tail \(T\) in \(-I\), and
\(J_0 = \{i : s_i \in I\}\) of size \(|J_0| = O(n^{1/2 - \alpha}\ln n)\).
Let \(b_-, b_+ \in \operatorname{int}(I)\) be the boundary tangents of
[non-supporting-exposed-edges.md](2026-12-02-non-supporting-exposed-edges.md).
Condition on the unordered multiset \(\mathcal{W}\) of the \(k\) tagged tail
gap words, retaining the event \(e = O(n^{2\alpha})\) and \(D \le 16 \ln n\)
(costing \(O(n^{-2})\)), so \(M = \sum w_{ij} \le \frac{1}{2} k(e + D)
= O(k n^{2\alpha})\).

**Theorem 3 (Unconditional Elimination of \(J_0\)).** *Let
\(\varepsilon \in (0, 1/2)\), \(\alpha \in (0, \varepsilon / 576)\), and
\(H = k^{1 - \varepsilon}\). Let \(\mathcal{E}_{\mathrm{rem}}\) be the event
that a simple polygon \(P\) has an exposed protected core pair \((u, v)\) on
the \(I\)-arc of \(\partial\operatorname{conv}(P)\) (empty tail gap between
\(u\) and \(v\)) such that at least one of \(u, v\) is a **non-supporting**
heavy core label in \(H_{\mathrm{core}} = \{i \in C : W_i > k^{1 - \varepsilon}\}\).
Then for every closed list \(s\) of length \(n \ge 3\),*
\[
  p(s) \le \Pr(\mathcal{E}_{\mathrm{rem}}) + O\big(n^{-1/2 - \alpha}\ln^2 n + n^{-1/2 - \varepsilon/192}\big).
  \tag{6}
\]
*In particular, the entire \(J_0\) exceptional set is closed, and only
non-supporting heavy core labels (\(|H_{\mathrm{core}}| = O(n^{\varepsilon/2 + 3\alpha})\))
remain.*

*Proof.* By the general-position perturbation and high-triple bound
(\(p(s) \le n^{-1}\)), we may assume general position and \(B = O(n^2 \ln n)\).
By Theorem 1(3) of
[non-supporting-exposed-edges.md](2026-12-02-non-supporting-exposed-edges.md),
every simple polygon \(P\) either:
1. has a strictly supporting hull chord with both endpoint steps in \(J_0\),
   which has probability at most
   \(\frac{(2 + 4H_{n-2})|J_0|}{n-1} = O(n^{-1/2 - \alpha}\ln^2 n)\); or
2. has an exposed vertex \(w\) on the \(I\)-arc of
   \(\partial\operatorname{conv}(P)\) whose incident edges \((u, v)\) form a
   protected core pair (neither in \(J_0\), empty gap between \(u\) and \(v\),
   \(-T \subset \operatorname{cone}(u, v)\)), exposed by some
   \(b \in \operatorname{int}(I)\).

Condition on a retained word multiset \(\mathcal{W}\). In case 2, if either
\(u\) or \(v\) belongs to \(H_{\mathrm{core}}\) and **strictly supports**
\(P\), equation (2) of
[exposed-corner-reduction.md](2026-12-02-exposed-corner-reduction.md) with
\(H = k^{1 - \varepsilon}\) bounds the conditional probability (note that
equation (2) uses only the empty neighboring gap and the \(u^\perp\)-projected
bridge, with no dependence on \(b\)) by
\[
  \frac{8 e M}{k(k - 1) H}
  = O\Big(\frac{e(e + D)}{k \cdot k^{1 - \varepsilon}}\Big)
  = O\big(n^{-1 + \varepsilon/2 + 4\alpha}\big).
\]

It remains to bound case 2 when **both** \(u\) and \(v\) are **light**
(\(W_u \le H\) and \(W_v \le H\)). Define the two disjoint core half-sets
\[
  C_- := \{c \in C : \det(b_-, c) < 0 \text{ and } \det(b_+, c) < 0\},
  \qquad
  C_+ := \{c \in C : \det(b_-, c) > 0 \text{ and } \det(b_+, c) > 0\}.
\]
Because the \(t\) highest-slope negative-\(x\) steps lie strictly in
\((\theta_{\mathrm{hi}}, 3\pi/2)\) (angle difference in \((\pi, 2\pi)\) from
every \(b \in \operatorname{int}(I)\)) and the \(t\) lowest-slope
negative-\(x\) steps lie strictly in \((\pi/2, \theta_{\mathrm{lo}})\)
(angle difference in \((0, \pi)\) from every \(b \in \operatorname{int}(I)\)),
we have \(|C_-| \ge t\) and \(|C_+| \ge t\), where \(t = (1/2 - o(1)) k\).
Fix a light-light protected core pair \(e = (u, v)\) (necessarily \(u \in C_-\)
and \(v \in C_+\) in counterclockwise traversal order; the clockwise
orientation is symmetric). Adjacency of \((u, v)\) in the core
cycle costs \(1/(k - 1)\), the empty gap between them costs \(e/k\), and by
the corner rectangle lemma ([corner-rectangle.md](2026-12-02-corner-rectangle.md)),
one of the two neighboring tail words \(W\) satisfies
\(-W \in [0, u] + [0, v]\), costing at most \(k w_{uv} / (k - 1)\) per side.

Conditional on \((u, v)\) adjacent, empty gap, and the specified neighboring
word \(W\) (say on the left) satisfying \(-W = \lambda u + \mu v\)
(\(0 \le \lambda, \mu \le 1\)), form the \(r = \lfloor (k - 2)/2 \rfloor\)
mirrored layers \((c_t^L, W_t^L)\) and \((c_t^R, W_t^R)\) as in
[exposed-corner-reduction.md](2026-12-02-exposed-corner-reduction.md). Put
\(c_t = c_t^L - c_t^R\) and \(w_t = W_t^L - W_t^R\). Conditional on the
unordered core matching, unordered word matching, and layer association, the
\(r\) layers have uniform order \(\pi \in S_r\) and independent fair signs
\(\sigma_t, \tau_t \in \{\pm 1\}\).

Since \(b \in \operatorname{int}(I)\) is a positive combination
\(b = \alpha_b b_- + \beta_b b_+\) (\(\alpha_b, \beta_b > 0\)), put
\(a_e(b_-) = \det(b_-, v - u) > 0\), \(a_e(b_+) = \det(b_+, v - u) > 0\), and
\[
  \theta = \frac{\alpha_b a_e(b_-)}{\alpha_b a_e(b_-) + \beta_b a_e(b_+)}
         \in (0, 1).
\]
Normalize every vector \(q \in \mathbb{R}^2\) by
\(X(q) = \det(b_-, q) / a_e(b_-)\) and \(Y(q) = \det(b_+, q) / a_e(b_+)\).
Because \(w\) minimizes \(\det(b, \cdot)\) over all vertices of \(P\) and
\(\det(b, v - u - W) \le 2 a_e(b)\), every partial sum
\((X_m, Y_m) = \sum_{s=1}^m (\sigma_{\pi(s)} X(c_{\pi(s)}) + \tau_{\pi(s)} X(w_{\pi(s)}),\,
\sigma_{\pi(s)} Y(c_{\pi(s)}) + \tau_{\pi(s)} Y(w_{\pi(s)}))\)
satisfies
\[
  \theta X_m + (1 - \theta) Y_m \le 2 \qquad (m = 1, \dots, r).
\]
Thus \(\mathcal{P} \subseteq \mathcal{P}_- \cup \mathcal{P}_+\), where
\(\mathcal{P}_-\) requires \(\theta \in [1/2, 1]\) and \(\mathcal{P}_+\)
requires \(\theta \in [0, 1/2]\).

We bound \(\Pr(\mathcal{P}_-)\); \(\Pr(\mathcal{P}_+)\) is identical with
\(b_-\) and \(b_+\) swapped. Re-parameterize \(\theta \in [1/2, 1]\) by
\(\lambda = 2\theta - 1 \in [0, 1]\), so
\[
  \theta X_m + (1 - \theta) Y_m = \lambda \tilde{X}_m + (1 - \lambda) \tilde{Y}_m,
  \qquad \tilde{X}_m := X_m,\quad \tilde{Y}_m := \frac{X_m + Y_m}{2}.
\]
Order all positive-weight light-light protected pairs by decreasing
\(a_{e'}(b_-)\), and let \(s = s_-(e) \in (0, M]\) be the cumulative weight up
to and including \(e\). Greedily select pairwise vertex-disjoint light-light
protected pairs \((p_1, q_1), \dots, (p_{l_-}, q_{l_-})\) avoiding \(u, v\)
from the prefix of weight \(s\): deleting the endpoints of \(e\) costs at most
\(2H\), and each selected pair deletes at most \(2H\), so
\(l_- \ge \max(0, \lfloor s/(2H) \rfloor - 1)\).

For each \(i \in \{1, \dots, l_-\}\), \(p_i \in C_-\) and \(q_i \in C_+\)
satisfy \(X(q_i) + |X(p_i)| = X(q_i) - X(p_i) \ge 1\), so either
\(X(q_i) \ge 1/2\) or \(|X(p_i)| \ge 1/2\). By pigeonhole, at least
\(l_- / 2\) labels on one side (say \(q \in C_+ \setminus \{v\}\)) satisfy
\(X(q) \ge 1/2\), while all \(|C_- \setminus \{u\}| \ge t - 1\) labels
\(p \in C_- \setminus \{u\}\) satisfy \(X(p) < 0\) and \(Y(p) < 0\) (and
symmetrically if at least \(l_- / 2\) labels \(p \in C_- \setminus \{u\}\)
have \(|X(p)| \ge 1/2\), pairing with all \(|C_+ \setminus \{v\}| \ge t - 1\)
labels \(q \in C_+ \setminus \{v\}\)). Every opposite-side pair \((p, q)\)
between these two disjoint sets -- at least \((l_- / 2)(t - 1) \ge l_- k / 5\)
pairs for large \(n\) -- satisfies
\[
  X(q - p) = X(q) + |X(p)| > \frac{1}{2}, \qquad
  Y(q - p) = Y(q) + |Y(p)| > 0,
\]
and therefore
\[
  \tilde{X}(q - p) > \frac{1}{2} > \frac{1}{4}, \qquad
  \tilde{Y}(q - p) = \frac{X(q - p) + Y(q - p)}{2} > \frac{1}{4}.
\]
Let \(Z\) count such opposite-side pairs in the uniform random mirrored
matching of \(C \setminus \{u, v\}\). Its mean is
\(\mu = \mathbb{E}[Z] \ge \frac{l_- k / 5}{k - 2} > \frac{l_-}{5}\). By the
size-bias two-swap coupling of
[sparse-seams-at-an-extremum.md](2026-12-02-sparse-seams-at-an-extremum.md)
(\(Z' \le Z + 3\), applied to the graph of these \(\ge l_- k / 5\) pairs),
\(\Pr(Z < \mu/4) \le e^{-\mu/10}\). Conditional on any matching with
\(Z \ge \mu/4\), Theorem 2 applied to \((\tilde{X}_m, \tilde{Y}_m)\) gives
\(\Pr(\mathcal{P}_- \mid Z \ge \mu/4) \le 25 (1 + \mu/4)^{-1/48}\). Hence
\[
  \Pr(\mathcal{P}_-) \le e^{-\mu/10} + 25 (1 + \mu/4)^{-1/48}
  \le C_1 (1 + \mu)^{-1/48}
\]
for an absolute constant \(C_1\).

When \(s \ge 8H\), we have \(l_- \ge \lfloor s/(2H) \rfloor - 1 \ge s/(4H)\),
hence \(\mu \ge s / (20 H)\) and
\(\Pr(\mathcal{P}_-) \le C_2 (H / s)^{1/48}\). When \(s < 8H\), we use
\(\Pr(\mathcal{P}_-) \le 1\). Summing the adjacency, empty-gap, and
neighboring-tag costs \(\frac{2 e w_e}{(k - 1)^2}\) over all light-light
protected pairs \(e\) gives
\[
  \sum_{e \text{ light-light}} \frac{2 e w_e}{(k - 1)^2} \Pr(\mathcal{P}_-)
  \le \frac{2e}{(k - 1)^2}
      \left(8H + C_2 H^{1/48} \int_0^M x^{-1/48}\,dx\right)
  = O\Big(\frac{e H}{k^2} + \frac{e}{k^2} H^{1/48} M^{47/48}\Big).
\]
Substituting \(M = O(k(e + D))\), \(H = k^{1 - \varepsilon}\),
\(k \asymp n^{1/2 + \alpha}\), \(e, e + D = O(n^{2\alpha})\), and
\(\alpha < \varepsilon / 576\):
- The first term is \(O((e/k) k^{-\varepsilon}) = O(n^{-1/2 - \varepsilon/2 + \alpha})\).
- The second term is
  \[
    O\Big(\frac{e}{k} (e + D)^{47/48} k^{-\varepsilon/48}\Big)
    = O\big(n^{-1/2 - \varepsilon/96 + 3\alpha}\big)
    = O\big(n^{-1/2 - \varepsilon/192}\big).
  \]
Adding the symmetric \(\mathcal{P}_+\) bound, both orientations, and the
\(O(n^{-2})\) word-multiset exception proves (6). QED.

---

## 4. Single Remaining Bottleneck

Theorem 3 completely eliminates \(J_0\) from the unconditional
\(1/\sqrt{n}\)-barrier reduction while retaining the full threshold
\(H = k^{1 - \varepsilon}\) of
[non-supporting-exposed-edges.md](2026-12-02-non-supporting-exposed-edges.md).
Breaking \(1/\sqrt{n}\) unconditionally now reduces to a **single** remaining
event: an exposed protected core pair \((u, v)\) on the \(I\)-arc of
\(\partial\operatorname{conv}(P)\) (empty gap between \(u\) and \(v\)) where
at least one of \(u, v\) is a **non-supporting heavy core label**
\(u \in H_{\mathrm{core}}\) (\(|H_{\mathrm{core}}| = O(n^{\varepsilon/2 + 3\alpha})\)).
Choosing \(\varepsilon = \beta / 2\) and \(\alpha = \beta / 2000\), **any**
conditional suppression \(O(k^{-\beta})\) (\(\beta > 0\)) on a single heavy
label given \((\mathcal{W}, E_u^{\mathrm{empty}})\) yields
\(p^*(n) = O(n^{-1/2 - \beta/384})\) and closes the entire problem
unconditionally.
