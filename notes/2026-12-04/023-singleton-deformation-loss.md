# Middle-Ray Conical Absorption Fails at Exact Depth Three: Exact Counterexamples and Deformation Event Analysis

**Base commit:** `e9f98088b6265e2e8f417be37feb818442184bbf` (`https://github.com/yescallop/rwd.git`)
**Attribution:** Gemini 4 Neon, independently audited.

Run `python3 notes/scripts/singleton-deformation-loss/verify_middle_ray_and_events.py`. Use `--json PATH` to emit the fixtures and event tables.
**Status summary:**
- **Middle-ray restriction of singleton conical absorption (`n ≥ 9`, exact closed Tukey depth $3$, distinct non-antipodal rays):** **FALSIFIED (`EXACT-FINITE`)** in proper-union determinant general position at both $n = 9$ (**M9**, unique middle-ray ratio $174/193 \approx 0.9016$) and $n = 10$ (**M10**, unique middle-ray ratio $4668/4945 \approx 0.9440$).
- **Full singleton conjecture (`CA-ADJ`) & outer-ray marking strategy:** **SURVIVES (`OPEN`)** — on both **M9** and **M10**, every non-middle eligible ray increases $T$, and the two outer rays of the unique depth-$3$ marking are the top-performing moves (ratios $248/193 \approx 1.285$ and $246/193 \approx 1.275$ on M9; $6948/4945 \approx 1.405$ and $6388/4945 \approx 1.292$ on M10), both dropping depth to $2$.
- **Linearity of candidate deformation parameters:** **PROVED-INFORMAL**, with **EXACT-FINITE** event tables for `G14` ($k=1, 5$) and `M9` ($k=8$).

---

## 1. Question and Verdict

We test whether every zero-sum list $s$ of exact closed Tukey depth $3$ with $n \ge 9$ distinct non-antipodal rays admits a **middle ray** $k$ of some minimum-depth marking $M = \{a, k, c\}$ whose conical absorption $s'$ into $(a, c)$ satisfies $T(s') \ge T(s)$. By the audited endpoint identity in `notes/2026-12-04/021-singleton-conical-absorption.md`, this is equivalent (for general-position $s'$) to:
$$C(s) - C(s(1^-)) \;\le\; \sum_{P' \text{ simple in } s'} \bigl(b(P'; -s_k) - 1\bigr).$$

**Verdict: FALSE (`EXACT-FINITE`).** Even in **proper-union determinant general position** (no zero proper subset sum and no collinear disjoint proper subset sums for either $s$ or $s'$), the middle-ray restriction fails at $n = 9$ (**M9**) and $n = 10$ (**M10**). On both witnesses, the depth-$3$ marking is **unique**, so there is only one middle ray; its interior deformation loss $C(s) - C(s(1^-))$ strictly exceeds the endpoint turn-slack $\sum (b - 1)$. Every other eligible absorption on M9 and M10 increases $T$. The full singleton conjecture remains open.

---

## 2. Exact General-Position Counterexamples (`EXACT-FINITE`)

Both fixtures below are verified in `notes/scripts/singleton-deformation-loss/verify_middle_ray_and_events.py` (exact depth $3$, full enumeration of all minimum-depth markings, proper-union determinant general position of $s$ and $s'$, and exact counts for every eligible absorption).

### Fixture M9 ($n = 9$, exact $d = 3$, proper-union determinant general position)
- **Exact vectors (0-based):**
  $$s_0=(-51,23),\; s_1=(14,-12),\; s_2=(-40,8),\; s_3=(174,-83),\; s_4=(25,-25),$$
  $$s_5=(446,-836),\; s_6=(-185,180),\; s_7=(-11,49),\; s_8=(-372,696).$$
- **CCW ray order:** $[7, 8, 6, 0, 2, 5, 4, 1, 3]$.
- **All minimum-depth markings ($d = 3$):** **Unique** marking $M = (7, 8, 6)$ with middle label $k = 8$.
- **Original counts:** $C(\text{M9}) = 5{,}404$, $T(\text{M9}) = 193/180 \approx 1.072222$.
- **All $9$ eligible absorptions (exact):**

| Absorbed $k$ | Neighbors $(i,j)$ | $C(s')$ | $T(s')$ | Ratio $T(s')/T(s)$ | Target depth $d'$ | Role |
| :---: | :---: | ---: | :---: | :---: | :---: | :--- |
| **8** | $(7, 6)$ | **696** | **$29/30 \approx 0.9667$** | **$174/193 \approx 0.9016$** | 2 | **Unique middle ray (FAILS)** |
| 6 | $(8, 0)$ | 992 | $62/45 \approx 1.3778$ | $248/193 \approx 1.2850$ | 2 | Outer ray of $M$ |
| 7 | $(3, 8)$ | 984 | $41/30 \approx 1.3667$ | $246/193 \approx 1.2746$ | 2 | Outer ray of $M$ |
| 4 | $(5, 1)$ | 956 | $239/180 \approx 1.3278$ | $239/193 \approx 1.2383$ | 3 | Non-marking ray |
| 1 | $(4, 3)$ | 944 | $59/45 \approx 1.3111$ | $236/193 \approx 1.2228$ | 3 | Non-marking ray |
| 3 | $(1, 7)$ | 902 | $451/360 \approx 1.2528$ | $451/386 \approx 1.1684$ | 3 | Non-marking ray |
| 0 | $(6, 2)$ | 896 | $56/45 \approx 1.2444$ | $224/193 \approx 1.1606$ | 3 | Non-marking ray |
| 2 | $(0, 5)$ | 896 | $56/45 \approx 1.2444$ | $224/193 \approx 1.1606$ | 3 | Non-marking ray |
| 5 | $(2, 4)$ | 880 | $11/9 \approx 1.2222$ | $220/193 \approx 1.1399$ | 3 | Non-marking ray |

### Fixture M10 ($n = 10$, exact $d = 3$, proper-union determinant general position)
- **Exact vectors (0-based):** obtained by splitting $s_0$ of M9 into $(-30, 14)$ and $(-21, 9)$:
  $$s_0=(-30,14),\; s_1=(14,-12),\; s_2=(-40,8),\; s_3=(174,-83),\; s_4=(25,-25),$$
  $$s_5=(446,-836),\; s_6=(-185,180),\; s_7=(-11,49),\; s_8=(-372,696),\; s_9=(-21,9).$$
- **All minimum-depth markings ($d = 3$):** **Unique** marking $M = (7, 8, 6)$ with middle label $k = 8$.
- **Original counts:** $C(\text{M10}) = 39{,}560$, $T(\text{M10}) = 989/1008 \approx 0.981151$.
- **Unique middle ray $k = 8 \to (7, 6)$:** $C(s') = 4{,}668$, $T(s') = 389/420 \approx 0.926190$, **ratio $= 4668/4945 \approx 0.943984 < 1$** ($d' = 2$).
- **All other $9$ eligible moves increase $T$:** top moves are the outer marking rays $k = 7$ (ratio $6948/4945 \approx 1.4051$, $d' = 2$) and $k = 6$ (ratio $6388/4945 \approx 1.2918$, $d' = 2$); remaining $7$ moves have ratios $1.057\text{--}1.256$ ($d' = 3$).

---

## 3. Geometric Mechanism Behind the Failure

In both **M9** and **M10**, the unique depth-$3$ marking $M = (7, 8, 6)$ places a **giant step** in the **middle** ($s_8 = (-372, 696)$, length $\approx 789$, nearly antipodal to the opposing giant $s_5 = (446, -836)$, length $\approx 948$), flanked by much shorter outer rays $s_7 = (-11, 49)$ (length $\approx 50$) and $s_6 = (-185, 180)$ (length $\approx 258$).
- Absorbing the **middle giant** $s_8$ into $(s_7, s_6)$ destroys the near-antipodal giant pair $(s_8, s_5)$ and distributes $s_8$'s length asymmetrically onto the flanking rays at wide angles, causing a heavy net loss of simple cyclic orders along the deformation that exceeds the endpoint turn-slack.
- Absorbing either **outer ray** ($s_7$ or $s_6$) instead reinforces the giant $s_8$ while still dropping closed Tukey depth to $2$, producing the two highest ratios ($1.285, 1.275$ on M9; $1.405, 1.292$ on M10).

**Consequence for depth-dropping strategies (`PROVED-INFORMAL` + `OPEN`):** In any singleton depth-$3$ list, every minimum-depth marking $M = (a, b, c)$ has at least **two** eligible rays: the middle ray $b$ is always eligible, and at least one of the two outer rays $a, c$ is also eligible because $(\theta_{\text{prev}, a} + \theta_{a, b}) + (\theta_{b, c} + \theta_{c, \text{next}}) < 2\pi$. Absorbing any eligible ray of $M$ still drops closed depth to $\le 2$. Thus **allowing any eligible ray of a minimum-depth marking $M$** (rather than only the middle ray) repairs M9 and M10 and remains an open reduction candidate.

---

## 4. Geometric Events Along the Deformation $s(\lambda)$ (`PROVED-INFORMAL` & `EXACT-FINITE`)

Along $s(\lambda)$ ($\lambda \in [0, 1)$), $s_k(\lambda) = (1-\lambda)s_k$, $s_i(\lambda) = (1+\lambda\alpha)s_i$, $s_j(\lambda) = (1+\lambda\beta)s_j$, and $s_m(\lambda) = s_m$ for $m \notin \{i, j, k\}$.

### Exact Linearity and Event Classification (`PROVED-INFORMAL`)
1. **Candidate parameters are rational for rational input in determinant general position:** Because every ray direction stays fixed ($s_m(\lambda) = c_m(\lambda)s_m$ with $c_m(\lambda) > 0$ on $[0, 1)$), adjacent edges never backtrack on $[0, 1)$. Simplicity of a cyclic order $P$ can change only when some vertex $V_a(\lambda)$ meets a non-adjacent closed edge $[V_b(\lambda), V_{b+1}(\lambda)]$, requiring
   $$\det\bigl(S_A(\lambda),\, s_m(\lambda)\bigr) = 0 \iff \det(U_A, s_m) + \lambda \det(W_A, s_m) = 0,$$
   where $S_A(\lambda) = U_A + \lambda W_A$ is the intervening proper subset sum and $m \notin A$. Initial determinant general position makes each relevant affine test nonzero at $0$. Every candidate critical parameter is therefore an isolated rational root $\lambda_* = -\det(U_A, s_m)/\det(W_A, s_m) \in \mathbb{Q} \cap (0, 1)$.
2. **Complementary-arc pairing:** For every root $\lambda_*$, $(A, m)$ and $(A^c \setminus \{m\}, m)$ satisfy $S_A(\lambda) + S_{A^c \setminus \{m\}}(\lambda) = -s_m(\lambda)$, so they share the exact same root (`raw_pairs = 2` generically).
3. **Local and global events.** At an isolated transverse interior
   vertex-edge contact, two incident edges pointing to the same side
   can create crossings on one side of the parameter. Other crossings
   can keep the order nonsimple throughout. Exact sets of orders on
   either side and at the event distinguish losses, gains and isolated
   contacts. Total counts alone cannot make that distinction.

### Exact Event Tables (`EXACT-FINITE`)
Using `notes/scripts/singleton-deformation-loss/verify_middle_ray_and_events.py`, we isolate every candidate rational root $\lambda_* \in (0, 1)$, evaluate exact counts on every open interval (using Stern-Brocot simplest rationals strictly between consecutive roots) and at every root $\lambda_*$, and independently verify the endpoint identity in pure Python:

| Fixture & move | Candidate roots | Active transitions | Point-contact-only | $C(0)$ | $C(1^-)$ | Loss $C(0)-C(1^-)$ | Endpoint gain $\sum(b-1)$ | Net $T'-T$ |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :---: |
| `G14`, $k=1 \to (0,4)$ | 8 | 4 | 0 | 44 | 32 | $12$ ($+4, -16$) | $0$ ($\text{avg } b = 1.000$) | $-1/2$ |
| `G14`, $k=5 \to (3,2)$ | 23 | 8 | 0 | 44 | 32 | $12$ ($+12, -24$) | $16$ ($\text{avg } b = 2.333$) | $+1/6$ |
| **`M9`, $k=8 \to (7,6)$** | **170** | **43** | not counted | **5,404** | **3,736** | **$1{,}668$** | **$1{,}136$** ($\text{avg } b = 2.632$) | **$-19/180$** |

- On **`M9`** ($k = 8 \to (7, 6)$): the scan evaluates all $170$ candidate roots and the intervening intervals. Across the $43$ recorded events, positive net interval jumps sum to $+44$ and negative net interval jumps sum to $-1{,}712$ (net $-1{,}668$). Pure-Python enumeration of all $696$ simple cyclic orders of `M9'` gives $\sum b(P'; -s_8) = 1{,}832$ ($b \in \{1, 3, 5\}$, $\operatorname{avg} b = 2.6322$), predicting $C(1^-) = 8 \cdot 696 - 1{,}832 = 3{,}736$ — matching the exact final open interval $(2467/2472, 1)$ to the integer. Even with $\operatorname{avg} b = 2.6322$, the interior loss $1{,}668$ exceeds $\sum (b-1) = 1{,}136$ by $532$.
- **Exact obstruction to a uniform middle-ray loss bound:** Any proposed inequality bounding $C(s) - C(s(1^-))$ by $\sum_{P'}(b(P'; -s_k) - 1)$ for the middle ray $k$ of a minimum-depth marking is refuted by `M9` ($1{,}668 > 1{,}136$) and `M10`.
