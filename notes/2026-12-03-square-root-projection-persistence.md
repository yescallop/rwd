# A square-root bound for persistence over an interval of directions

**PROVED-INFORMAL.** In the signed-layer lemma of Section 4 of the
[end-to-end audit](2026-12-03-sub-sqrt-n-audit.md), the probability that
some normalized projection stays below 2 is at most
\[
                 C\frac{\log(2+z)}{\sqrt{1+z}},
\]
where $z$ is the number of core differences with both coordinates at
least $1/4$ after individual sign choices. Arbitrary word differences,
ties, and unequal magnitudes are allowed.

Apply the finite minimax cycle identity from the audit before revealing
any cycle sums. For a fixed auxiliary cycle containing $j\ge1$ good
labels, fix a parameter. Their $j$ coefficients in its scalar signed
sum have absolute value at least $1/4$. Flip signs to make the coefficients
positive and condition on all the other signs in this cycle. The subsets
of positive signs whose sum (including the fixed offset) lies in
$[-2,2]$ intersect each maximal Boolean chain in at most nine sets:
each added positive sign increases the sum by at least $1/2$. Average
over chains obtained by random permutation of the $j$ labels. A given
set of size $i$ has inclusion probability $1/\binom ji$, so the
proportion of all sign vectors in that interval is at most
$9\binom{j}{\lfloor j/2\rfloor}2^{-j}=O(j^{-1/2})$. After removing
the conditioning on the other signs the full sum is symmetric.
Thus the chance of a scalar sum at most 2 is at most
$q_j=\min(1,1/2+C_0j^{-1/2})$, uniformly over fixed parameters.

Erase all nongood indices from cycle notation. The retained permutation
is uniform on $z$ labels. Conditional on the full cycle partition, keep
only cycles with at least one good label. If their parameter intervals
intersect, the leftmost feasible parameter is 0 or comes from one of
these cycles. Condition on that cycle alone and apply the fixed-parameter
bounds to all others. Since $q_j\ge1/2$, the cost is at most
$(1+2N)\prod_C q_{|C|}$, with sizes and cycle count $N$ taken in the
erased permutation. The choice of the endpoint can depend on all the
signs of its determining cycle.

Let $a_s=\mathbb E_{S_s}\prod_C q_{|C|}$, $a_0=1$. Counting by cycle
multiplicities as in the audit gives the formal series
\[
 \sum_{s\ge0}a_s t^s=(1-t)^{-1/2}
       \exp\left(\sum_{j\ge1}(q_j-1/2)t^j/j\right).
\]
The exponential has coefficients $b_i=O((i+1)^{-3/2})$. For elementary
details, use the norm $\|v\|=\sup_i(i+1)^{3/2}|v_i|$. Splitting the
convolution at $i/2$ proves $\|v*w\|\le K\|v\|\|w\|$ with an
absolute $K$ since $\sum(i+1)^{-3/2}<\infty$. The sequence in the
exponent has finite norm and zero constant term, so its exponential
series divided by factorials has finite norm. The coefficients of
$(1-t)^{-1/2}$ are $4^{-i}\binom{2i}i=O((1+i)^{-1/2})$.
Convolving with $b$ and splitting at $s/2$ gives
$a_s=O((1+s)^{-1/2})$: the first half uses $\sum b_i<\infty$ and the
second half costs $O((1+s)^{-3/2}\sqrt{1+s})$.

Distinguishing a cycle in the multiplicity count gives
$\mathbb E[N\prod_C q_{|C|}]=\sum_{j=1}^s(q_j/j)a_{s-j}$.
Splitting at $s/2$ bounds this by $O(\log(2+s)/\sqrt{1+s})$, as
claimed. The square-root power already occurs for one projection with
zero buffer and equal generic symmetric increments, by the scalar
cycle lemma. The proof makes no claim about optimality of the logarithm.
