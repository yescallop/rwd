# General Depth 3 Exploration: `two_short_rises` (`CYC_TALL`) & Universal $k = 0$ Core

**Date**: 2026-12-08 (UTC+8)
**Track**: Track 1 / General Arbitrary Depth 3
**Status**: Exact `__int128` C++ exploration (`scratch/two_short_rises/`): `CYC_TALL` and pointwise `Tall-SEP` survive with **0 violations** for $s = 2, 3$; `WFIXED` and $\pi_R^{\text{cyc}}$ refuted; hardest unrestricted depth-3 maximizers at $n = 9, 10$ always have $k(\ell^*) \ge n - 4$ (`IndividualDrop` / `one_short_rise`), while universal $k = 0$ has massive slack (`1.314` / `1.349` vs `2.0`).

## 1. Exact Fibering Hierarchy for $s = 2, 3$
- **Falsified**: Linear tall-rise order $\sigma_{\text{lin}}$ (`336 > 240` at $s=2, k=3$); cyclic order of ALL rises $\pi_R^{\text{cyc}}$ (`62 > 60` at $s=2, k=3$); cyclic tall order + fixed relative order of $w$ (`WFIXED`: `364 > 360` at $s=2, k=3$, `846 > 840` at $s=2, k=4$, `854 > 840` at $s=3, k=3$).
- **Survives (`0` violations)**:
  - **`CYC_TALL`** (cyclic tall order $\sigma$, summing over ALL placements of $(t_1, t_2, w_0, \dots, w_{s-1})$ including all $s!$ orders of $w$): tight `1.0000` across $s = 2$ ($k = 2..8$) and $s = 3$ ($k = 2..6$), `0/100k` SA violations.
  - **Pointwise `Tall-SEP` bound** ($\le 2\frac{(k+s+1)!}{(k+1)!}$ per non-adjacent $\rho$ of $T \cup \{t_1, t_2\}$): tight `1.0000` across $s = 2$ ($k = 3..8$) and $s = 3$ ($k = 3..6$), even at strict Tukey depth 3.

## 2. General Depth-3 Without Tall Rises ($k = 0$) at $n = 9, 10$
- Unrestricted strict depth-3 max $(n-1)p(s)$: **`1.4952`** (`7,536/10,080` at $n=9$, `max_k_any_dir = 4`) and **`1.5440`** (`62,256/80,640` at $n=10$, `max_k_any_dir = 6`, `one_short_rise`!).
- Fixed-axis $k_y = 0$ attains the exact same maxima by rotating an `IndividualDrop` (`max_k_any_dir = 7` at $n=10$) or `one_short_rise` (`max_k_any_dir = 5` at $n=9$) configuration.
- **Universal $k = 0$ (`UNIV_K0_ALL_DIRS`, $k(\ell) = 0$ for every depth-3 direction $\ell$)**: drops sharply to **`1.3143`** ($n=9$) and **`1.3490`** ($n=10$), leaving `~0.65` slack below `2.0`.
