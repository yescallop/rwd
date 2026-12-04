"""Seeded smoke search for low pooled ratios among unique-marking n=9 lists."""

import math
import random
from fractions import Fraction
from functools import cmp_to_key

from verify_marked_ray import closed_depth, conical_absorb, det, exact_count
from rwd_ext_lib import min_depth_markings


def angle_order_distinct(steps):
    n = len(steps)
    for a in range(n):
        if steps[a] == (0, 0):
            return None
        for b in range(a + 1, n):
            if det(steps[a], steps[b]) == 0:
                return None
    def cmp_idx(i, j):
        x, y = steps[i]
        u, v = steps[j]
        h1 = y > 0 or (y == 0 and x > 0)
        h2 = v > 0 or (v == 0 and u > 0)
        if h1 != h2:
            return -1 if h1 else 1
        c = x * v - y * u
        return (c < 0) - (c > 0)
    return sorted(range(n), key=cmp_to_key(cmp_idx))


def eval_pooled_worst(steps, ord_idx):
    d, mks = min_depth_markings(steps)
    if d != 3:
        return None
    n = len(steps)
    c0 = exact_count(steps)
    if c0 == 0:
        return None
    pos_of = {idx: p for p, idx in enumerate(ord_idx)}
    cache = {}
    worst_R = Fraction(100, 1)
    worst_M = worst_margin = None
    for M in mks:
        sc2 = 0
        for k in M:
            if k not in cache:
                p = pos_of[k]
                s2 = conical_absorb(steps, k, ord_idx[(p - 1) % n], ord_idx[(p + 1) % n])
                if s2 is None:
                    return None
                cache[k] = exact_count(s2)
            sc2 += cache[k]
        margin = (n - 2) * sc2 - 3 * c0
        R = Fraction((n - 2) * sc2, 3 * c0)
        if R < worst_R:
            worst_R, worst_M, worst_margin = R, M, margin
    return worst_R, worst_margin, worst_M, c0, mks


def make_seed(n, mode, rng):
    M9 = [(-51, 23), (14, -12), (-40, 8), (174, -83), (25, -25), (446, -836), (-185, 180), (-11, 49), (-372, 696)]
    if mode == 0 and n == 9:
        return list(M9), angle_order_distinct(M9)
    for _ in range(500):
        if mode == 1:
            pts = []
            for lo, hi in [(40, 75), (105, 140)]:
                a = math.radians(rng.uniform(lo, hi))
                sc = rng.randint(500, 1500)
                pts.append((int(round(sc * math.cos(a))), int(round(sc * math.sin(a)))))
            a3 = math.radians(rng.uniform(15, 165))
            sc3 = rng.randint(10, 400)
            pts.append((int(round(sc3 * math.cos(a3))), int(round(sc3 * math.sin(a3)))))
            pts.append((-pts[0][0] + rng.randint(-60, 60), -pts[0][1] + rng.randint(-60, 60)))
            pts.append((-pts[1][0] + rng.randint(-60, 60), -pts[1][1] + rng.randint(-60, 60)))
            for _ in range(n - 6):
                a = math.radians(rng.uniform(190, 350))
                sc = rng.randint(10, 200)
                pts.append((int(round(sc * math.cos(a))), int(round(sc * math.sin(a)))))
            pts.append((-sum(x for x, _ in pts), -sum(y for _, y in pts)))
        else:
            pts = []
            for _ in range(n - 1):
                sc = int(10 ** rng.uniform(0.5, 3.3))
                a = rng.uniform(0, 2 * math.pi)
                pts.append((int(round(sc * math.cos(a))), int(round(sc * math.sin(a)))))
            pts.append((-sum(x for x, _ in pts), -sum(y for _, y in pts)))
        oidx = angle_order_distinct(pts)
        if oidx is not None and closed_depth(pts) == 3:
            return pts, oidx
    return None, None


def perturb(pts, rng):
    n = len(pts)
    npts = [list(p) for p in pts]
    mt = rng.randrange(4)
    if mt == 0:
        i, j = rng.sample(range(n), 2)
        mag = rng.choice([2, 10, 40, 150, 400])
        dx, dy = rng.randint(-mag, mag), rng.randint(-mag, mag)
        npts[i][0] += dx
        npts[j][0] -= dx
        npts[i][1] += dy
        npts[j][1] -= dy
    elif mt == 1:
        i, j, k = rng.sample(range(n), 3)
        fac = rng.choice([-0.7, -0.4, -0.15, 0.15, 0.4, 0.8, 1.5, 3.0])
        dx, dy = int(round(npts[k][0] * fac)), int(round(npts[k][1] * fac))
        npts[k][0] += dx
        npts[k][1] += dy
        npts[i][0] -= dx // 2
        npts[i][1] -= dy // 2
        npts[j][0] -= (dx - dx // 2)
        npts[j][1] -= (dy - dy // 2)
    elif mt == 2:
        i, j = rng.sample(range(n), 2)
        ang = rng.choice([-0.3, -0.1, -0.02, 0.02, 0.1, 0.3])
        c, s = math.cos(ang), math.sin(ang)
        nx, ny = int(round(npts[i][0] * c - npts[i][1] * s)), int(round(npts[i][0] * s + npts[i][1] * c))
        dx, dy = nx - npts[i][0], ny - npts[i][1]
        npts[i][0] = nx
        npts[i][1] = ny
        npts[j][0] -= dx
        npts[j][1] -= dy
    else:
        i, j = rng.sample(range(n), 2)
        dx, dy = -(npts[i][0] * 2) // 3, -(npts[i][1] * 2) // 3
        npts[i][0] += dx
        npts[i][1] += dy
        npts[j][0] -= dx
        npts[j][1] -= dy
    cand = [(x, y) for x, y in npts]
    return cand if max(max(abs(x), abs(y)) for x, y in cand) <= 5 * 10**6 else None


def main():
    # The score is recorded only when the list has a unique marking.
    rng = random.Random(2026120499)
    best_u = Fraction(100, 1)
    for rs in range(10):
        pts, oidx = make_seed(9, rs % 2 + 1, rng)
        if pts is None:
            continue
        ev = eval_pooled_worst(pts, oidx)
        if ev is None:
            continue
        cur_R, _, _, _, mks = ev
        if len(mks) == 1 and cur_R < best_u:
            best_u = cur_R
        for _ in range(30):
            cand = perturb(pts, rng)
            if cand is None:
                continue
            nord = angle_order_distinct(cand)
            if nord is None:
                continue
            ev = eval_pooled_worst(cand, nord)
            if ev is None:
                continue
            nR, _, _, _, nmks = ev
            if nR <= cur_R:
                pts, oidx, cur_R = cand, nord, nR
                if len(nmks) == 1 and nR < best_u:
                    best_u = nR
    print(f"Unique-marking (#mks=1) smoke search min R_pool = {best_u} ({float(best_u):.6f})")


if __name__ == "__main__":
    main()
