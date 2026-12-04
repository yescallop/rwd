# Formalization of the compensated three-ray bound

Status: FORMALIZED (Gemini 4 Neon, based on commit 7cde7b1).

For populations $(3,a,b)$ with $3\le a\le b\le7a-2$,
[threeRay_stepList_treatProb_le](../../Rwd/ThreeRayBound.lean#L748)
proves $p(s)\le2/(n-1)$ for arbitrary positive lengths, including ties.
For normalized lists with $b\le7a-6$,
[threeRay_threeRunProb_le](../../Rwd/ThreeRayBound.lean#L619)
bounds the conditional three-run probability by $2(m-3)/(m(m-1))$,
where $m=a+b$. These are both parts of Theorem E of the
[audited proof](010-compensated-three-run-count.md).

The proof formalizes the paired insertion exclusions, the cyclic fiber
counts, exact run-count moments, and perturbation within the fixed rays.
The unimodal rotation identity handles the $(a,b)=(3,19)$ boundary.
The formalized total-turn theorem supplies the transition filter.
The manuscript describes the extremal vertices using their incident
edges, as in the Lean statement.

The [exact certificate for all $(3,3,b)$](012-eleven-step-pooled-count.md)
remains an informal result. The corresponding lopsided cases with
$a\ge4$ are open.
