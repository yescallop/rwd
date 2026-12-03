# Research Log — 2026-12-01

Entries are newest first. Statuses describe the results at the time of the entry. See the [research frontier](../FRONTIER.md) for current status and the [notes index](../README.md#research-logs) for other dates.

| Area | Status | Summary |
| :--- | :--- | :--- |
| Directional variance & depth 2 | `PROVED-INFORMAL` | [All-list leverage bound](002-directional-variance.md) proves $p(s)\le 32 e^{-cK}$ ($K=1/\max_i s_i^T Q^{-1} s_i$) plus deletion form, critical-depth planar-chord obstruction, and strict depth-2 gap for $l,h\ge 2$. |
| Small-step insertion | `PROVED-INFORMAL` | [Empty-gap inequalities](003-small-steps-and-empty-gaps.md) preserve the normalized upper bound under single-sector small-step insertion and give the conjectured bound for the Remark 6.14 family and the sparse two-axis tiny-step family. |
| First unconditional vanishing bound (historical) | `FORMALIZED` | Supporting chords + finite Bohnenblust–Spitzer + Beta–Binomial exposure barrier (`Rwd.SpitzerBarrier`, `Rwd.LowDepth`) established $p^*(n) \to 0$ before the current `LowDepth` proof replaced `SpitzerBarrier`. |
| Obstructions & finite $n = 7, 8, 9$ | `DEAD-END` | Distilled bounded-window + turning-number obstruction, 1D marked-seam tightness, and $n = 7..9$ angular-relaxation post-mortem in [001-barriers-and-finite-exploration.md](001-barriers-and-finite-exploration.md). |
| First high-depth threshold ($d \ge 30\sqrt{n\ln n}$) | `FORMALIZED` | Universal $3$-step crossing lemma + sharp triple count + 3-block factorization confirm `MainConjecture` for $d \ge 30\sqrt{n\ln n}$ (`Rwd.HighDepth`), later sharpened to $4\sqrt{n\ln n}$. |
| Depth $\le 2$ & $n \le 6$ | `FORMALIZED` | Half-plane bound, openness/LSC, $H$-periodic depth-$2$ charging, and $n \in \{3,4,5,6\}$ confirmations (`Rwd.HalfPlane`, `Rwd.DepthTwo`, `Rwd.SmallCases`). |
