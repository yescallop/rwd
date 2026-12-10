# Wave 56A: Shaving `CenteredBridge` $L^4 \to L^3$ for Unconditional $O(n^{-2/3}(1+\ln n)^2)$

**Date**: 2026-12-08 (UTC+8)
**Track**: Track 3 (Unconditional Planar Upper Bound)
**Status**: Path B **`GO`** for Stage 3 Lean 4 formalization (`Rwd/TwoThirds/CenteredBridgeCube.lean`), improving `ContractedChord.lean`'s $O(n^{-2/3}(1+\ln n)^{7/3})$ to **$O(n^{-2/3}(1+\ln n)^2)$**. Path A (breaking exponent $-2/3$) is `NO-GO` for immediate formalization due to `TinyTrim+OneGiantJ` ($\Pr(\text{simp} \mid E_G) \approx 0.18$) and $r \ge 2$ random-chord obstructions.

## 1. Path B: Elementary $O(L^3/|G|)$ Upgrade to `CenteredBridge`
Replacing the uniform anti-concentration parameter $q = A/l$ in `Rwd/TwoThirds/CenteredBridge.lean` with cycle-length-dependent $q_j := M/\sqrt{z_{\min}(j)+1} \le A/\sqrt{j g / K}$ on $[a, b]$ with **$a = \lceil \frac{13}{c_0}\frac{K l}{g}\rceil$** (saving $l^1$ over $K l^2/g$) and $b = \lfloor K/(200 l)\rfloor$, $m = 2\lceil 10 l\rceil$:
1. **Heterogeneous `adaptive_direction_bound`** (for all $N \ge 0$, eliminating the `q⁻¹` envelope):
   $$\Pr\!\left(\exists \theta \in [0,1],\ \forall r,\ |\mathrm{proj}(\theta, V_r)| \le B_0\right) \le \prod_{r=1}^N q_r + 2\sum_{r=1}^N \prod_{s \ne r} q_s.$$
2. **Heterogeneous Bonferroni + Exact Weighted Cycle Factorial Moments** (verified to `0.0000000000` on $S_9$ in `scratch/wave56a/verify_centered_l3.cpp`):
   For $u_j = 1 - q_j \in [0,1]$ and even $m$ with $m b \le K$, $\mathbb{E}[\sum_{|T|=i}\prod_{C\in T} u_{|C|}] = \frac{1}{i!}(\sum_{j=a}^b u_j/j)^i$, yielding $\mathbb{E}[\prod q_{|C|}] \le e^{-\lambda_u} + \frac{\lambda_u^{m+1}}{(m+1)!}$.
3. **Exact Omit-1 Cycle Identity** (verified to `0.0000000000` on $S_9$):
   $$\mathbb{E}_{\sigma \in S_K}\!\left[\sum_{C^*} \prod_{C \ne C^*} q_{|C|}\right] = \sum_{j^*=a}^b \frac{1}{j^*} \mathbb{E}_{\sigma' \in S_{K-j^*}}\!\left[\prod q_{|C|}\right].$$
   Since $(m+1)b < K$, the same Bonferroni bound holds on every $S_{K-j^*}$.
4. **Elementary Telescoping**: $\frac{1}{j^{3/2}} \le \frac{2}{\sqrt{j-1}} - \frac{2}{\sqrt{j}}$ gives $\sum_{j=a}^b \frac{q_j}{j} \le \frac{3A}{\sqrt{(13/c_0)l}} = O(1)$, so $e^{-\lambda_u} \le e^{O(1)} \frac{a}{b+1} = O(l^2/g)$ and multiplying by $(1+2\lambda) = O(l)$ yields $\mathrm{bridgePersistProb} \le C \cdot \frac{(1+\ln K)^3}{|G|}$.
5. **Re-optimized Five-Term Bound**: With Term 2 $= O(L/k)$ (`ContractedChord`), Term 3 $= O((k/n)^2 L^4)$, and Terms 4+5 $= O(h/n + (k/n) L^4/h)$, setting $t = \lceil n^{2/3}/L\rceil$ and $h = \lceil n^{1/3} L^{3/2}\rceil$ gives **$p^*(n) \le C \cdot n^{-2/3}(1+\ln n)^2$** unconditionally for all $n \ge 3$.

## 2. Path A Findings (Exponent $-2/3$ Obstructions)
- On `TinyTrim+OneGiantJ`, the giant step $G \in J$ achieves $\Pr(\text{IsSimpleWalk} \mid E_G) \approx 0.18 = \Theta(1)$ despite $B = \Theta(n^2)$ and $|P_G|, |N_G| \ge t$; breaking $-2/3$ requires splitting $J = J_{\text{heavy}} \cup J_{\text{light}}$ plus a uniform polynomial open-walk bound on $J_{\text{light}}$ and $r \ge 2$ random-chord control.
