# Remaining kernel proof obligations

A result enters the manuscript as a proved formal statement only after its complete Lean proof passes. The chronological log and Python programs remain research aids. They do not establish a theorem in the kernel.

## Improved low-depth bound and uniform vanishing

The target is

$$p(s)\le \frac{2d+C d(1+\ln d)H_{n-2}}{n-1},\qquad
p^*(n)=O((1+\ln n)^{5/2}/\sqrt n).$$

The supporting-chord existence theorem is now proved in `Rwd.LowDepth`, including adjacent marked steps. Strict-root uniqueness and cyclic-prefix spacing are proved in `Rwd.PermutationMaxima`. The deterministic implication from bounds on the positive-part sum and total to bounds on each cycle sum is proved in `Rwd.Certificates`.

The following connections still have no kernel proof.

1. The finite Bohnenblust–Spitzer identity equating the distribution of the prefix maximum with that of the sum of positive cycle sums. This needs a proved bijection on labeled permutations or another elementary counting proof. The identities checked on 461 multisets establish finite examples only.
2. The pivot-cycle exposure law and the uniform cycle-sum probability bound `C/(1+h)`. An elementary binomial atom estimate, the exposure conditioning, and the iteration over residual lists must all be proved. The finite exposure recurrence checks do not imply this arbitrary-length estimate.
3. The global two-arc count. It must connect independent cyclic rotations of complementary label sets to the supporting chord, then incorporate the adjacent marked-pair condition, average over subsets and sum over arc lengths. The geometric and cyclic-root lemmas alone do not prove a bound on `StepList.treatProb`.
4. The final analytic combination of the resulting low-depth bound with the verified high-depth theorem. Its hypotheses must use the actual minimum depth. No improved low-depth bound is assumed as an axiom or exposed as a proved theorem.

## Exact maxima at seven and eight steps

`Rwd.CountingCertificates` proves the weighted loss inequality, inverse-multiplicity specialization and integer pruning threshold. `Rwd.HighDepth` already proves the three-step crossing obstruction. The determinant consistency rules are proved in `Rwd.Certificates`.

The remaining requirements are the geometric-to-angular reduction, the turning-number necessity or an elementary replacement, a verified certificate data representation and evaluator, and kernel proofs that the complete set of arrangements and assignments obeys the 106 and 700 ceilings. The Python bit-mask calculations have not been imported as Lean theorems. The reductions of `MainConjecture` therefore still begin at seven steps.

A diagnostic attempt to avoid turning and use only the present forbidden-triple relaxation gives 162 survivors out of 360 at seven steps. That relaxation cannot establish the required ceiling of 120. Thus dropping the turning step is not justified by the existing count.

## Bounded windows and turning number

The three-direction construction, local simplicity of every qualifying cyclic window, total turning calculation, uniform labeled composition count and positive limiting subevent frequency remain to be formalized. The finite check at `m=11, q=2, b=3` supplies one example. It does not prove the all-length proposition or its limiting assertion.

These major results are absent from the manuscript's proved statements until their kernel obligations are complete. The current manuscript retains the verified cubic low-depth bound and the reduction to `n ≥ 7`.
