# Archived formalization attempt for depth-3 `one_short_rise`

**Status:** PARTIAL (3 of 6 closing pillars complete upstream; 3 pillars in progress across 5 tracks). Archived outside the verified trunk.
**Attribution:** Gemini 4 Neon.
**Upstream handoff base:** `accf7ca57b84948de1395dbfddf0807b97aadfb6`.
**Archived patch scope:** 147 new files under `Rwd/DepthThree/OneShortRise*.lean` (371,916 lines; external imports: `Rwd.DepthThree.IndividualDropModel`, `Rwd.DepthThree.IndividualDropSep`, `Rwd.Eight`).

[Download the archived patch and handoff](archives/one-short-rise-formalization.zip).
The archive contains `one-short-rise.patch` (all 147 `Rwd/DepthThree/OneShortRise*.lean` modules, without modifying `Rwd.lean` or any tracked trunk files), `README.txt`, and `UPSTREAM-HANDOFF.md` (the wrap-up handoff and six-pillar report from the upstream session, with runtime/session paths stripped). The patch was replayed cleanly in a temporary Git index and matched all 147 archived paths.

## Objective and six-pillar architecture

This attempt targeted the all-$n$ ($n \ge 3$), coordinate-free, arbitrary-direction depth-3 bound `Rwd.treatProb_le_of_three_descents_one_short_rise` via the capped symmetric-split assembly hook `near_tog_resid5_le_20_add_unusedSwapSlack_cap_of_L2_L3peak_L5` (`OneShortRiseFsymCap.lean`) and the conditional assembly theorem `treatProb_le_of_normOneShortRise_of_resid5` (`OneShortRiseAssembly.lean`). After the 23 core/assembly modules (~56.3k lines), the remaining work decomposed into 6 disjoint closing pillars (124 `*Close*` modules totaling 315,592 lines):

1. **`hpeak_mpmp` — COMPLETE upstream** (`OneShortRiseAltPeakClose.lean`, 7,731 lines).
2. **`hPP_ceil` — COMPLETE upstream** (`OneShortRisePosPosClose.lean`, 11,769 lines; `F_sym_OSR_le_ten_of_pos_pos`).
3. **`hMM` — COMPLETE upstream** (`OneShortRiseNegNegClose.lean`..`Close3.lean`, 27,498 lines; `F_sym_OSR_le_zero_of_neg_neg`).
4. **`hpeak_ppmm_w` — PARTIAL** (`OneShortRisePPMMClose.lean`..`Close24.lean`; ~1.5 modules remaining). Upstream diagnostics disproved three planned `Q3` bridges by explicit full-cycle counterexamples ($k = 5, 6$) and isolated a unified replacement (`y3n_neg_and_hr3_of_Lg_prev_three_of_Rn_four_of_sum5_le_zero_OSR`).
5. **`hpeak_mpmm` + `hpeak_ppmp` — PARTIAL** (`OneShortRiseMPMMClose.lean`..`Close25.lean` plus `Leaves.lean`..`Leaves9.lean`, `Leaves11.lean`, `Leaves12.lean`; ~2–3 modules remaining across main and leaves tracks).
6. **`hPP_nbr` and `hPK` — PARTIAL** (`OneShortRisePPNbrClose.lean`..`Close25.lean` and `OneShortRisePPNbrPKClose.lean`..`Close25.lean`; ~2–4 modules remaining on each track).

## Local checks and curation notes

- Static checks on all 147 archived Lean files confirm **0 `sorry`s in Lean code**, **0 custom axioms**, **0 `native_decide`**, and **0 lines exceeding 100 characters**. The only external `Rwd` imports are `Rwd.DepthThree.IndividualDropModel`, `Rwd.DepthThree.IndividualDropSep`, and `Rwd.Eight`, all of which live in the verified trunk.
- The 147 archived modules were **not** locally compiled as a whole (371,916 lines of case-analysis Lean code); the upstream session reported all 147 modules `.olean`-built and lint-clean in its environment (detailed in `UPSTREAM-HANDOFF.md` inside the archive).
- **Lessons learned:** Although the capped symmetric-split bound ($\sum T_{\mathrm{sym}} \le 40$, $|G^+_L| \le 1$, $|G^+_R| \le 1$) had zero violations across hundreds of thousands of adversarial exact `__int128` instances up to $k = 20$, tight boundary configurations at $k = 5..8$ repeatedly broke single-gap/single-order intermediate bridges and drove hand-authored local casework past 370k lines. Future depth-3 work beyond `IndividualDrop` should prefer global invariants or automated LP/Farkas certificates over hand-authored local case trees.
