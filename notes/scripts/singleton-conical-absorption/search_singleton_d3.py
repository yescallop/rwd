#!/usr/bin/env python3
"""Reproducible search and stress checks for singleton CA-ADJ at exact depth 3 (n >= 9).

Runs:
  1. MC evaluation of all eligible absorptions on tie-broken perturbations of W3, W4, W5.
  2. Exact adversarial hill-climbing search at n=9, exact depth 3.
  3. Structured high-T / giant-step depth-3 singleton family checks at n=9, 10, 12, 15.
"""

import random
from fractions import Fraction

from verify_singleton_absorption import (
    angle_order_distinct,
    break_ray_ties,
    build_kray_fan,
    closed_depth,
    conical_absorb,
    exact_scaled,
    mc_prob,
)


def eval_ca_exact(steps, ord_idx):
    n = len(steps)
    T0 = exact_scaled(steps)
    if T0 == 0:
        return Fraction(100, 1), T0
    best_r = Fraction(-1, 1)
    for pos in range(n):
        k, i, j = ord_idx[pos], ord_idx[(pos - 1) % n], ord_idx[(pos + 1) % n]
        s2 = conical_absorb(steps, k, i, j)
        if s2 is None:
            continue
        r = exact_scaled(s2) / T0
        if r > best_r:
            best_r = r
    return best_r, T0


def eval_ca_mc(steps, ord_idx, n_samples=150000, seed=42):
    n = len(steps)
    _, p0, se0 = mc_prob(steps, n_samples=n_samples, seed=seed)
    T0, seT0 = (n - 1) * p0, (n - 1) * se0
    best_r, best_info = -1.0, None
    min_r = 1e9
    for pos in range(n):
        k, i, j = ord_idx[pos], ord_idx[(pos - 1) % n], ord_idx[(pos + 1) % n]
        s2 = conical_absorb(steps, k, i, j)
        if s2 is None:
            continue
        _, p2, se2 = mc_prob(s2, n_samples=n_samples, seed=seed + 100 + pos)
        T2 = (n - 2) * p2
        r = T2 / T0
        min_r = min(min_r, r)
        if r > best_r:
            best_r = r
            best_info = (k, T2, (n - 2) * se2, closed_depth(s2))
    return best_r, min_r, T0, seT0, best_info


def check_perturbed_w3_w5():
    print("=== 1. MC Check of Tie-Broken W3, W4, W5 (exact d=3 preserved) ===")
    cases = [
        ("W3_n12_d3", build_kray_fan([1, 1, 100], [1, 1, 100], [((3, 4), [1, 1, 1]), ((4, 3), [1, 1, 1])])),
        ("W4_n13_d3", build_kray_fan([1, 1, 50], [1, 1, 50], [((1, 2), [1, 1, 1, 1]), ((2, 1), [1, 1, 1])])),
        ("W5_n13_d3", build_kray_fan([1, 1, 50], [1, 1, 50], [((1, 3), [1, 1, 1]), ((1, 1), [1, 1]), ((3, 1), [1, 1])])),
    ]
    for name, base in cases:
        pert, ord_idx = break_ray_ties(base, scale=100, eps=3, seed=123)
        assert closed_depth(pert) == 3
        max_r, min_r, T0, se0, best = eval_ca_mc(pert, ord_idx, n_samples=200000, seed=42)
        assert max_r > 1.25 and min_r < 1.0
        print(f"  Perturbed {name}: d=3, T0={T0:.4f}+/-{se0:.4f}, min_r={min_r:.4f} (Q4), max_r={max_r:.4f} (axis k={best[0]}, d'={best[3]})")


def search_n9_exact():
    print("\n=== 2. Exact Adversarial Search at n=9, exact d=3 (15 restarts x 30 steps) ===")
    rng = random.Random(20261204)
    n = 9
    best_r = Fraction(100, 1)
    best_T = None
    evaluated = 0
    for rs in range(15):
        for _ in range(400):
            pts = [(rng.randint(-400, 400), rng.randint(-400, 400)) for _ in range(n - 1)]
            pts.append((-sum(x for x, _ in pts), -sum(y for _, y in pts)))
            ord_idx = angle_order_distinct(pts)
            if ord_idx is not None and closed_depth(pts) == 3:
                break
        else:
            continue
        cur_r, cur_T = eval_ca_exact(pts, ord_idx)
        evaluated += 1
        if cur_r < best_r:
            best_r, best_T = cur_r, cur_T
        for _ in range(30):
            npts = [list(p) for p in pts]
            i, j = rng.sample(range(n), 2)
            mag = rng.choice([5, 25, 100])
            dx, dy = rng.randint(-mag, mag), rng.randint(-mag, mag)
            npts[i][0] += dx; npts[j][0] -= dx
            npts[i][1] += dy; npts[j][1] -= dy
            cand = [(x, y) for x, y in npts]
            nord = angle_order_distinct(cand)
            if nord is None or closed_depth(cand) != 3:
                continue
            nr, nT = eval_ca_exact(cand, nord)
            evaluated += 1
            if nr <= cur_r:
                pts, ord_idx, cur_r, cur_T = cand, nord, nr, nT
                if cur_r < best_r:
                    best_r, best_T = cur_r, cur_T
    assert best_r >= 1
    print(f"  n=9 exact search ({evaluated} lists): min(max_ratio)={best_r} ({float(best_r):.6f}), T={best_T} ({float(best_T):.5f})")


def check_structured_giant():
    print("\n=== 3. Structured 1-Giant + 2-Tiny/Small Depth-3 Singleton Family (n=9, 10, 12, 15) ===")
    for n in [9, 10, 12, 15]:
        k_up = n - 3
        for label, sc in [("tiny=1", 1), ("small=100", 100), ("med=500", 500)]:
            down = [(-sc, -sc * 10), (1, -5000), (sc, -sc * 10)]
            tx, ty = -sum(x for x, _ in down), -sum(y for _, y in down)
            up = [[int(round(-400 + 800 * (m + 0.37) / k_up)), ty // k_up + (m % 5) * 3] for m in range(k_up)]
            up[-1][0] += tx - sum(p[0] for p in up)
            up[-1][1] += ty - sum(p[1] for p in up)
            pts = down + [(x, y) for x, y in up]
            ord_idx = angle_order_distinct(pts)
            assert ord_idx is not None and closed_depth(pts) == 3
            if n <= 10:
                max_r, T0 = eval_ca_exact(pts, ord_idx)
                assert max_r >= 1
                print(f"  EXACT n={n:2d} {label:9s}: T0={str(T0):10s} ({float(T0):.4f}), max_r={str(max_r):12s} ({float(max_r):.4f})")
            else:
                max_r, _, T0, se0, best = eval_ca_mc(pts, ord_idx, n_samples=100000, seed=42)
                assert max_r > 1.3
                print(f"  MC    n={n:2d} {label:9s}: T0={T0:.4f}+/-{se0:.4f}, max_r={max_r:.4f} (k={best[0]}, d'={best[3]})")


if __name__ == "__main__":
    check_perturbed_w3_w5()
    search_n9_exact()
    check_structured_giant()
    print("\nAll singleton search and stress checks passed.")
