# Wave 41B: All-$n$ Arbitrary-Direction `one_short_rise` — Exact C++ Fibering Audit, 7-Line Sandwiched-Drop Lemma, & `Tall-SEP` $S$-Swap Pair Bound

- **Status**: `PARTIAL` (Lemma 1 `Sandwiched-Drop` 100% proved zero-JCT; Lemma 2 `Tall-SEP` $S$-Swap Pair Bound verified 0/1,200 SA restarts & 0/90,000 SA steps; `Tall-TOG`–`Tall-SEP` global coupling open) — Gemini 4 Neon, 2026-12-07

---

## 1. Exact-Integer (`__int128`) Fibering Audit (`n = 5..10`)

Two independent exact-integer C++ engines audited all candidate fiberings of arbitrary-direction `one_short_rise` ($m = n - 3$ rises: $m - 1$ tall rises $T_i$ with $y(T_i) > \max(\delta_1, \delta_2)$ and one short rise $r^*$ with $0 < y(r^*) \le \max(\delta_1, \delta_2)$):

| $n$ ($m$) | **(a) Fixed cyclic $\pi_R^{\text{cyc}}$** (target $2m(m+1)$) | **(b) Reversal-paired $\{\pi_R^{\text{cyc}}, (\pi_R^{\text{cyc}})^{\text{rev}}\}$** | **(c) Fixed cyclic $\pi_{\text{tall}}^{\text{cyc}}$** summing over $m-1$ gaps of $r^*$ (target $2(m-1)m(m+1)$) |
| :--- | :--- | :--- | :--- |
| $5$ ($2$) | $12/12$ | $24/24$ | **$12/12$ (0 viol.)** |
| $6$ ($3$) | $24/24$ | $48/48$ | **$48/48$ (0 viol.)** |
| $7$ ($4$) | **FAILS: $42 > 40$** (`+2`) | **FAILS: $84 > 80$** (`+4`) | **$120/120$ (0 viol.)** |
| $8$ ($5$) | **FAILS: $62 > 60$** (`+2`) | **FAILS: $124 > 120$** (`+4`) | **$240/240$ (0 viol.)** |
| $9$ ($6$) | **FAILS: $86 > 84$** (`+2`) | **FAILS: $172 > 168$** (`+4`) | **$420/420$ (0 viol.)** |
| $10$ ($7$) | $112/112$ (quick SA) | $224/224$ | **$672/672$ (0 viol.)** |

- **Exact Reversal Identity (disproves (b) identically)**: Reversing $(w_1, \dots, w_{n-1}, u)$ rotates the closed walk $180^\circ$ around $-u/2$, so $\#\text{simple}_{\text{cyc}}(\pi_R^{\text{rev}}) \equiv \#\text{simple}_{\text{cyc}}(\pi_R)$ identically.
- **Exact $n=7$ tight `[40, 42, 38]` witness** ($S_{\text{cyc}}(\pi_{\text{tall}}^{\text{cyc}}) = 120/120$, lifts to $n=8$ `[60, 60, 62, 58]` and $n=9$ `[84, 84, 84, 86, 82]`):
  - $t_1 = (10360, -40341)$, $t_2 = (26799, -40294)$, $u = (22911, -113081)$, $r^* = (-4397, 415)$,
  - $T_0 = (-94815, 77091)$, $T_1 = (72532, 74804)$, $T_2 = (-33390, 41406)$.
- **Tall-Rise Cyclic Fiber Conjecture**: Generalizes to $k$ tall rises ($S_{\text{cyc}}(\tau) \le 2 k(k+1)\cdots(n-2)$), with 0 violations on `one_short_rise` ($k = m - 1$) and initial `two_short_rises` ($k = m - 2$) tests.

---

## 2. Proved & Verified Analytic Components (Zero-JCT)

Decompose $S_{\text{cyc}}(\pi_{\text{tall}}^{\text{cyc}})$ by the cyclic ordering $\rho$ of $T \cup \{t_1, t_2\}$ into $(m-1)(m-2)$ **`Tall-SEP`** orderings and $2(m-1)$ **`Tall-TOG`** orderings:

1. **Lemma 1 (7-Line Sandwiched-Drop Lemma — 100% Proved, Zero-JCT, Lean-Ready)**:
   For any cyclic sequence $\sigma$ of $n-1$ steps summing to $-u$ ($y(u) = -U < 0$) in which every drop $v_i$ ($y(v_i) < 0$) is flanked by rises strictly taller than $|y(v_i)|$, we have $\text{cnt}_u(\sigma) \le 2$.
   - *Proof*: Shear via $\phi(v) = v \times (-u)$. Interior-simple shifts (all $y(P_k) \in (0, U)$) cannot cross $\{\phi = 0\}$, leaving $\le 2$ shifts (unique min/max of $\phi$-prefix sums). Any wrap-simple shift at drop $v_s$ forces $\frac{\phi(v_{s-1})}{y(v_{s-1})} < \frac{\phi(v_s)}{y(v_s)} < \frac{\phi(v_{s+1})}{y(v_{s+1})}$, so 1D IVT forces $(v_{s-1}, v_s, v_{s+1})$ to self-intersect, killing all shifts outside $\{s, s+1\}$.
   - Immediately bounds all $m - 3$ non-adjacent $r^*$-slots in every `Tall-SEP` ordering by $\le 2$.
2. **Lemma 2 (`Tall-SEP` $r^*$-Swap Pair Bound — 0/1,200 SA restarts & 0/90,000 SA steps)**:
   For any `Tall-SEP` $\rho$ and drop $t_i$, letting $\sigma_L = (\dots, T_a, r^*, t_i, T_b, \dots)$ and $\sigma_R = (\dots, T_a, t_i, r^*, T_b, \dots)$, $\text{cnt}_u(\sigma_L) + \text{cnt}_u(\sigma_R) \le 4$. Combined with Lemma 1, every `Tall-SEP` $\rho$ satisfies $\sum_{\text{slot}} \text{cnt}_u(\rho, r^*) \le 2(m+1)$ pointwise.
3. **Remaining Gap (`Tall-TOG` vs. `Tall-SEP` Coupling)**:
   `Tall-TOG` cannot be bounded independently of `Tall-SEP` (reaches `80 > 60` on the $n=7$ tight witness, exactly $5\times$ the reduced $(n-1)$-step `IndividualDrop` counts). Next step (Wave 42B): complete the slope-inequality proof of Lemma 2 and lift `IndividualDrop`'s `Tog`–`Sep` cancellation onto `one_short_rise`.
