#!/usr/bin/env python3
"""Reproducible exploratory scan for:
  1. 4-ray profiles (n=4..10, d=1..3) under existential conical absorption.
  2. Adversarial hill-climbing on CA-ADJ (all-singleton rays, K=n, d<=3).
  3. Adversarial check of Weaker Reduction 1 (CA + Same-Ray Merge) on 4-ray lists.
"""

import math
import random
from fractions import Fraction

from verify_counterexamples import (
    build_kray_fan,
    conical_absorb_exact,
    det,
    exact_count_c,
    group_rays,
    has_antipodal,
    independent_closed_depth,
    same_ray_merge,
)


def exact_T(steps):
    return Fraction(exact_count_c(steps), math.factorial(len(steps) - 2))


def best_ca_ratio(steps):
    rays = group_rays(steps)
    K = len(rays)
    T0 = exact_T(steps)
    if T0 == 0:
        return Fraction(1, 1), T0
    best_r = Fraction(-1, 1)
    seen = set()
    for m in range(K):
        rm, rp, rn = rays[m], rays[(m - 1) % K], rays[(m + 1) % K]
        u, v, w = steps[rp[0]], steps[rn[0]], steps[rm[0]]
        if det(u, v) <= 0 or det(w, v) <= 0 or det(u, w) <= 0:
            continue
        for k in rm:
            for i in rp:
                for j in rn:
                    key = (m, steps[k], steps[i], steps[j])
                    if key in seen:
                        continue
                    seen.add(key)
                    s2, _, _ = conical_absorb_exact(steps, k, i, j)
                    r = exact_T(s2) / T0
                    if r > best_r:
                        best_r = r
    return best_r, T0


def best_ca_or_merge_ratio(steps):
    r_ca, T0 = best_ca_ratio(steps)
    rays = group_rays(steps)
    r_m = Fraction(-1, 1)
    seen = set()
    for m, rm in enumerate(rays):
        if len(rm) < 2:
            continue
        for ia in range(len(rm)):
            for ib in range(ia + 1, len(rm)):
                i, j = rm[ia], rm[ib]
                key = (m, min(steps[i], steps[j]), max(steps[i], steps[j]))
                if key in seen:
                    continue
                seen.add(key)
                s2 = same_ray_merge(steps, i, j)
                r = exact_T(s2) / T0
                if r > r_m:
                    r_m = r
    return max(r_ca, r_m), r_ca, r_m, T0


def scan_4ray_profiles():
    print("=== 1. 4-ray profile scan (random + extreme weights) ===")
    rng = random.Random(20261204)
    profiles = [
        (1, 1, 1, 1), (2, 1, 1, 1), (2, 2, 1, 1), (2, 2, 2, 1),
        (2, 2, 2, 2), (2, 2, 3, 1), (2, 2, 3, 2), (3, 3, 2, 1),
        (3, 3, 2, 2), (3, 3, 3, 1),
    ]
    for m1, m2, m3, m0 in profiles:
        n = m1 + m2 + m3 + m0
        trials = 40 if n <= 8 else 15
        min_r = Fraction(100, 1)
        for t in range(trials):
            if t == 0:
                w1 = [1] * (m1 - 1) + [50]
                w2 = [1] * m2
                w3 = [1] * m3
                w0 = [1] * m0
                a, b, c, d = 1, 2, 2, 1
            else:
                w1 = [rng.randint(1, 100) for _ in range(m1)]
                w2 = [rng.randint(1, 100) for _ in range(m2)]
                w3 = [rng.randint(1, 100) for _ in range(m3)]
                w0 = [rng.randint(1, 100) for _ in range(m0)]
                while True:
                    a, b, c, d = [rng.randint(1, 20) for _ in range(4)]
                    if b * c > a * d:
                        break
            s = build_kray_fan(w1, w2, [((a, b), w3), ((c, d), w0)])
            r, _ = best_ca_ratio(s)
            if r < min_r:
                min_r = r
        print(f"  profile {(m1, m2, m3, m0)} (n={n:2d}, d={min(m1, m2, m3+m0)}): min(max_CA_ratio)={min_r} ({float(min_r):.6f})")


def stress_ca_adj():
    print("\n=== 2. Adversarial hill-climbing on CA-ADJ (all-singleton rays, K=n) ===")
    for n, td, restarts, steps in [(6, 2, 10, 25), (7, 2, 8, 20), (7, 3, 8, 20), (8, 3, 5, 15)]:
        rng = random.Random(500 + 10 * n + td)
        best_r = Fraction(100, 1)
        for _ in range(restarts):
            for _ in range(300):
                pts = [(rng.randint(-300, 300), rng.randint(-300, 300)) for _ in range(n - 1)]
                pts.append((-sum(x for x, _ in pts), -sum(y for _, y in pts)))
                if (0, 0) in pts:
                    continue
                rays = group_rays(pts)
                if len(rays) != n or has_antipodal(pts, rays):
                    continue
                d, _ = independent_closed_depth(pts)
                if d == td:
                    break
            else:
                continue
            cur_r, _ = best_ca_ratio(pts)
            if cur_r < best_r:
                best_r = cur_r
            for _ in range(steps):
                npts = [list(p) for p in pts]
                i, j = rng.sample(range(n), 2)
                dx = rng.choice([-20, -5, -1, 1, 5, 20])
                dy = rng.choice([-20, -5, -1, 1, 5, 20])
                npts[i][0] += dx; npts[j][0] -= dx
                npts[i][1] += dy; npts[j][1] -= dy
                cand = [(x, y) for x, y in npts]
                if (0, 0) in cand:
                    continue
                rays = group_rays(cand)
                if len(rays) != n or has_antipodal(cand, rays):
                    continue
                d, _ = independent_closed_depth(cand)
                if d != td:
                    continue
                nr, _ = best_ca_ratio(cand)
                if nr <= cur_r:
                    pts, cur_r = cand, nr
                    if cur_r < best_r:
                        best_r = cur_r
        assert best_r >= 1, f"Unexpected CA-ADJ failure at n={n}, d={td}"
        print(f"  CA-ADJ n={n} d={td}: min(max_CA_ratio)={best_r} ({float(best_r):.6f})")


def stress_ca_plus_merge():
    print("\n=== 3. Checking Weaker Reduction 1 (CA + Same-Ray Merge) on adversarial 4-ray profiles ===")
    for prof, angles in [
        ((2, 2, 3, 2), (1, 2, 2, 1)),
        ((2, 2, 3, 3), (1, 2, 2, 1)),
        ((3, 3, 3, 3), (3, 4, 4, 3)),
        ((3, 3, 4, 3), (1, 2, 2, 1)),
    ]:
        m1, m2, m3, m0 = prof
        a, b, c, d = angles
        w1 = [1] * (m1 - 1) + [100]
        w2 = [1] * (m2 - 1) + ([100] if m2 >= 3 else [1])
        s = build_kray_fan(w1, w2, [((a, b), [1] * m3), ((c, d), [1] * m0)])
        comb, r_ca, r_m, T0 = best_ca_or_merge_ratio(s)
        assert comb >= 1
        print(f"  {prof} (d={min(m1, m2, m3+m0)}): T0={T0}, best_CA={r_ca} ({float(r_ca):.5f}), "
              f"best_Merge={r_m} ({float(r_m):.5f}), combined={comb} ({float(comb):.5f})")


if __name__ == "__main__":
    scan_4ray_profiles()
    stress_ca_adj()
    stress_ca_plus_merge()
    print("\nAll stress checks completed.")
