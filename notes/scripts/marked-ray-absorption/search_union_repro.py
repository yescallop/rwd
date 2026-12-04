"""Seeded n=9 smoke searches for the union average and best marked move."""

import math
import random
from fractions import Fraction

from search_pooled_repro import angle_order_distinct
from verify_marked_ray import conical_absorb, exact_count, min_depth_markings


def eval_union(steps, oidx):
    d, mks = min_depth_markings(steps)
    if d != 3:
        return None
    n = len(steps)
    c0 = exact_count(steps)
    if c0 == 0:
        return None
    U = sorted({x for M in mks for x in M})
    po = {idx: p for p, idx in enumerate(oidx)}
    c2 = {}
    for k in U:
        p = po[k]
        s2 = conical_absorb(steps, k, oidx[(p - 1) % n], oidx[(p + 1) % n])
        if s2 is None:
            return None
        c2[k] = exact_count(s2)
    uavg = Fraction((n - 2) * sum(c2.values()), len(U) * c0)
    bmov = Fraction((n - 2) * max(c2.values()), c0)
    return uavg, bmov, c0, U, mks, c2


def make_seed(n, regime, rng):
    for _ in range(600):
        pts = []
        for _ in range(n - 1):
            sc = int(10 ** rng.uniform(0.5, 3.3))
            a = rng.uniform(0, 2 * math.pi)
            pts.append((int(round(sc * math.cos(a))), int(round(sc * math.sin(a)))))
        pts.append((-sum(x for x, _ in pts), -sum(y for _, y in pts)))
        oidx = angle_order_distinct(pts)
        if oidx is None:
            continue
        d, mks = min_depth_markings(pts)
        if d != 3:
            continue
        if regime == "unique" and len(mks) != 1:
            continue
        if regime == "multi" and len(mks) < 2:
            continue
        return pts, oidx
    return None, None


def perturb(pts, rng):
    n = len(pts)
    npts = [list(p) for p in pts]
    i, j = rng.sample(range(n), 2)
    mag = rng.choice([5, 25, 100, 300])
    dx, dy = rng.randint(-mag, mag), rng.randint(-mag, mag)
    npts[i][0] += dx
    npts[j][0] -= dx
    npts[i][1] += dy
    npts[j][1] -= dy
    cand = [(x, y) for x, y in npts]
    return cand if max(max(abs(x), abs(y)) for x, y in cand) <= 5 * 10**6 else None


def run_smoke(label, n, regime, obj, restarts, steps, seed):
    rng = random.Random(seed)
    best_v = Fraction(100, 1)
    for _ in range(restarts):
        pts, oidx = make_seed(n, regime, rng)
        if pts is None:
            continue
        ev = eval_union(pts, oidx)
        if ev is None:
            continue
        cur_v = ev[0] if obj == "union_avg" else ev[1]
        best_v = min(best_v, cur_v)
        for _ in range(steps):
            cand = perturb(pts, rng)
            if cand is None:
                continue
            nord = angle_order_distinct(cand)
            if nord is None:
                continue
            d, nmks = min_depth_markings(cand)
            if d != 3 or (regime == "unique" and len(nmks) != 1) or (regime == "multi" and len(nmks) < 2):
                continue
            ev = eval_union(cand, nord)
            if ev is None:
                continue
            nv = ev[0] if obj == "union_avg" else ev[1]
            if nv <= cur_v:
                pts, oidx, cur_v = cand, nord, nv
                best_v = min(best_v, nv)
    print(f"  {label:22s}: min {obj} = {best_v} ({float(best_v):.6f})")


if __name__ == "__main__":
    print("=== Reproducible Smoke Runs (n=9, exact d=3) ===")
    run_smoke("UnionAvg-Unique-n9", 9, "unique", "union_avg", 8, 25, 2026120411)
    run_smoke("UnionAvg-Multi-n9", 9, "multi", "union_avg", 8, 25, 2026120421)
    run_smoke("BestMarked-n9", 9, "any", "best_move", 8, 25, 2026120431)
