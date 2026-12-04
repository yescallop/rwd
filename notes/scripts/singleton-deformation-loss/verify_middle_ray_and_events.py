#!/usr/bin/env python3
"""Self-contained exact verifier for:
  1. Disproof of the middle-ray conical-absorption restriction at exact depth 3
     in full general position: M9 (n=9, ratio 174/193) and M10 (n=10, ratio 4668/4945),
     verifying every depth-3 marking and every eligible absorption.
  2. Exact critical-parameter deformation event isolation along s(lambda) for
     G14 (k=1 and k=5) and M9 (unique middle ray k=8), grouping simultaneous events,
     distinguishing single-parameter contacts from interval transitions, and
     independently verifying the endpoint identity in pure Python.
"""

import argparse
import json
import math
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from fractions import Fraction
from functools import cmp_to_key
from itertools import combinations, permutations

_build = tempfile.TemporaryDirectory(prefix="rwd-deformation-")
_build_path = Path(_build.name)
_engine = Path(__file__).resolve().parent.parent / "intermediate-reductions"
shutil.copyfile(_engine / "rwd_ext_lib.py", _build_path / "rwd_ext_lib.py")
subprocess.run([
    "cc", "-Wall", "-Wextra", "-Werror", "-O3", "-shared", "-fPIC",
    str(_engine / "rwd_ext.c"), "-o", str(_build_path / "librwd_ext.so"),
], check=True)
sys.path.insert(0, _build.name)

from rwd_ext_lib import closed_depth, conical_absorb, exact_count, exact_scaled, min_depth_markings


def det(a, b):
    return a[0] * b[1] - a[1] * b[0]


def sgn(v):
    return (v > 0) - (v < 0)


def in_open_cone(v, u, w):
    d = det(u, w)
    if d == 0:
        return False
    a = det(v, w)
    b = det(u, v)
    if d < 0:
        d, a, b = -d, -a, -b
    return a > 0 and b > 0


def half_open_intersect_frac(a, b, c, d):
    if max(a[0], b[0]) < min(c[0], d[0]) or max(c[0], d[0]) < min(a[0], b[0]):
        return False
    if max(a[1], b[1]) < min(c[1], d[1]) or max(c[1], d[1]) < min(a[1], b[1]):
        return False
    ab = (b[0] - a[0], b[1] - a[1])
    cd = (d[0] - c[0], d[1] - c[1])
    denom = det(ab, cd)
    if denom == 0:
        if det(ab, (c[0] - a[0], c[1] - a[1])) != 0:
            return False
        axis = 0 if ab[0] != 0 else 1
        da = ab[axis]
        tc = Fraction(c[axis] - a[axis], da) if isinstance(da, int) else (c[axis] - a[axis]) / da
        td = Fraction(d[axis] - a[axis], da) if isinstance(da, int) else (d[axis] - a[axis]) / da
        if tc < td:
            return max(Fraction(0), tc) < min(Fraction(1), td)
        lo, hi = max(Fraction(0), td), min(Fraction(1), tc)
        return lo < hi or (lo == hi == Fraction(0) and td < Fraction(0) == tc)
    ca = (c[0] - a[0], c[1] - a[1])
    t = Fraction(det(ca, cd), denom) if isinstance(denom, int) else det(ca, cd) / denom
    u = Fraction(det(ca, ab), denom) if isinstance(denom, int) else det(ca, ab) / denom
    return Fraction(0) <= t < Fraction(1) and Fraction(0) <= u < Fraction(1)


def is_simple_exact_frac(steps_frac, perm):
    n = len(perm)
    verts = [(Fraction(0), Fraction(0))]
    for idx in perm:
        dx, dy = steps_frac[idx]
        verts.append((verts[-1][0] + dx, verts[-1][1] + dy))
    for a in range(n):
        for b in range(a + 1, n):
            if half_open_intersect_frac(verts[a], verts[a + 1], verts[b], verts[b + 1]):
                return False
    return True


def count_blocked_slots_pure_python(steps_prime, neg_sk):
    n = len(steps_prime)
    used = [False] * n
    used[0] = True
    perm = [0]
    verts = [(0, 0), steps_prime[0]]
    total_simple = 0
    sum_b = 0
    min_b = 10**9
    max_b = 0

    def dfs(depth):
        nonlocal total_simple, sum_b, min_b, max_b
        if depth == n - 1:
            last = next(idx for idx in range(1, n) if not used[idx])
            a, b = verts[-1], (0, 0)
            for r in range(n - 1):
                if half_open_intersect_frac(a, b, verts[r], verts[r + 1]):
                    return
            perm.append(last)
            total_simple += 1
            b_cnt = 0
            for r in range(n):
                if in_open_cone(neg_sk, steps_prime[perm[r - 1]], steps_prime[perm[r]]):
                    b_cnt += 1
            assert b_cnt >= 1 and b_cnt % 2 == 1
            sum_b += b_cnt
            min_b = min(min_b, b_cnt)
            max_b = max(max_b, b_cnt)
            perm.pop()
            return
        px, py = verts[-1]
        for idx in range(1, n):
            if used[idx]:
                continue
            dx, dy = steps_prime[idx]
            nx, ny = px + dx, py + dy
            bad = False
            for r in range(depth):
                if half_open_intersect_frac((px, py), (nx, ny), verts[r], verts[r + 1]):
                    bad = True
                    break
            if bad:
                continue
            used[idx] = True
            perm.append(idx)
            verts.append((nx, ny))
            dfs(depth + 1)
            verts.pop()
            perm.pop()
            used[idx] = False

    dfs(1)
    return total_simple, sum_b, min_b, max_b


def angle_order_distinct(steps):
    n = len(steps)
    assert sum(x for x, _ in steps) == 0 and sum(y for _, y in steps) == 0
    for a in range(n):
        assert steps[a] != (0, 0)
        for b in range(a + 1, n):
            assert det(steps[a], steps[b]) != 0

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


def is_general_position(steps):
    labels = range(len(steps))
    sums = {}
    for size in range(1, len(steps)):
        for subset in combinations(labels, size):
            x = sum(steps[i][0] for i in subset)
            y = sum(steps[i][1] for i in subset)
            if x == 0 and y == 0:
                return False
            sums[frozenset(subset)] = (x, y)
    for (a, va), (b, vb) in combinations(sums.items(), 2):
        if len(a) + len(b) < len(steps) and a.isdisjoint(b):
            if det(va, vb) == 0:
                return False
    return True


def find_depth3_markings(steps, ord_idx):
    d, mks = min_depth_markings(steps)
    assert d == 3 and closed_depth(steps) == 3
    n = len(steps)
    pos_of = {idx: p for p, idx in enumerate(ord_idx)}
    details = []
    middles = set()
    for M in mks:
        ps = sorted(pos_of[x] for x in M)
        if (ps[0] + 1) % n == ps[1] and (ps[1] + 1) % n == ps[2]:
            triple = (ord_idx[ps[0]], ord_idx[ps[1]], ord_idx[ps[2]])
        elif (ps[1] + 1) % n == ps[2] and (ps[2] + 1) % n == ps[0]:
            triple = (ord_idx[ps[1]], ord_idx[ps[2]], ord_idx[ps[0]])
        elif (ps[2] + 1) % n == ps[0] and (ps[0] + 1) % n == ps[1]:
            triple = (ord_idx[ps[2]], ord_idx[ps[0]], ord_idx[ps[1]])
        else:
            raise AssertionError("Non-consecutive depth-3 marking")
        middles.add(triple[1])
        details.append({"ordered_triple": list(triple), "middle_label": triple[1]})
    return sorted(middles), details


def deformation_coeffs(steps, k, i, j):
    ix, iy = steps[i]
    jx, jy = steps[j]
    kx, ky = steps[k]
    d = ix * jy - iy * jx
    na = kx * jy - ky * jx
    nb = ix * ky - iy * kx
    if d < 0:
        d, na, nb = -d, -na, -nb
    assert d > 0 and na > 0 and nb > 0
    alpha, beta = Fraction(na, d), Fraction(nb, d)
    u = [(Fraction(x), Fraction(y)) for x, y in steps]
    v = [(Fraction(0), Fraction(0)) for _ in steps]
    v[k] = (-u[k][0], -u[k][1])
    v[i] = (alpha * u[i][0], alpha * u[i][1])
    v[j] = (beta * u[j][0], beta * u[j][1])
    return u, v, alpha, beta


def candidate_critical_params(steps, k, i, j):
    n = len(steps)
    u, v, alpha, beta = deformation_coeffs(steps, k, i, j)
    roots = {}
    for size in range(1, n - 1):
        for A in combinations(range(n), size):
            wx = sum(v[idx][0] for idx in A)
            wy = sum(v[idx][1] for idx in A)
            if wx == 0 and wy == 0:
                continue
            ux = sum(u[idx][0] for idx in A)
            uy = sum(u[idx][1] for idx in A)
            A_set = set(A)
            for m in range(n):
                if m in A_set:
                    continue
                c0 = det((ux, uy), u[m])
                c1 = det((wx, wy), u[m])
                if c1 == 0:
                    continue
                lam = -c0 / c1
                if Fraction(0) < lam < Fraction(1):
                    roots.setdefault(lam, []).append((list(A), m))
    return sorted(roots.keys()), roots, u, v, alpha, beta


def eval_at_lam(u, v, lam):
    return [(u[m][0] + lam * v[m][0], u[m][1] + lam * v[m][1]) for m in range(len(u))]


def simplest_rational_between(a, b):
    lo_n, lo_d = 0, 1
    hi_n, hi_d = 1, 0
    while True:
        mn, md = lo_n + hi_n, lo_d + hi_d
        m = Fraction(mn, md)
        if m <= a:
            denom = a.denominator * hi_n - a.numerator * hi_d
            k = max(1, (a.numerator * lo_d - a.denominator * lo_n) // denom) if denom > 0 else 1
            lo_n += k * hi_n
            lo_d += k * hi_d
        elif m >= b:
            denom = b.numerator * lo_d - b.denominator * lo_n
            k = max(1, (b.denominator * hi_n - b.numerator * hi_d) // denom) if denom > 0 else 1
            hi_n += k * lo_n
            hi_d += k * lo_d
        else:
            return m


def frac_steps_to_int(sf):
    L = 1
    for x, y in sf:
        L = math.lcm(L, x.denominator, y.denominator)
    pts = [(int(x * L), int(y * L)) for x, y in sf]
    g = 0
    for x, y in pts:
        g = math.gcd(g, math.gcd(abs(x), abs(y)))
    return [(x // g, y // g) for x, y in pts] if g > 1 else pts


def analyze_events_exact(name, steps, k, i, j, use_pure_python_orders=False):
    n = len(steps)
    sorted_lams, root_map, u, v, alpha, beta = candidate_critical_params(steps, k, i, j)
    bounds = [Fraction(0)] + sorted_lams + [Fraction(1)]

    events = []
    pt_contacts = 0 if use_pure_python_orders else None
    if use_pure_python_orders:
        all_perms = [(0,) + p for p in permutations(range(1, n))]
        mid_sets = [
            {p for p in all_perms if is_simple_exact_frac(eval_at_lam(u, v, simplest_rational_between(bounds[r], bounds[r + 1])), p)}
            for r in range(len(bounds) - 1)
        ]
        c0 = len(mid_sets[0])
        c_end = len(mid_sets[-1])
        for idx, lam in enumerate(sorted_lams):
            left, right = mid_sets[idx], mid_sets[idx + 1]
            at_pt = {p for p in all_perms if is_simple_exact_frac(eval_at_lam(u, v, lam), p)}
            gained, lost = len(right - left), len(left - right)
            pt_only = len((left & right) - at_pt)
            pt_contacts += pt_only
            if gained or lost or pt_only:
                events.append({
                    "lambda": str(lam), "lambda_float": float(lam),
                    "C_left": len(left), "C_at": len(at_pt), "C_right": len(right),
                    "gained": gained, "lost": lost, "point_contact_only": pt_only,
                    "raw_pairs": len(root_map[lam]),
                })
    else:
        mid_counts = [
            exact_count(frac_steps_to_int(eval_at_lam(u, v, simplest_rational_between(bounds[r], bounds[r + 1]))))
            for r in range(len(bounds) - 1)
        ]
        c0 = mid_counts[0]
        c_end = mid_counts[-1]
        for idx, lam in enumerate(sorted_lams):
            cl, cr = mid_counts[idx], mid_counts[idx + 1]
            ca = exact_count(frac_steps_to_int(eval_at_lam(u, v, lam)))
            if cl != cr or ca != cl:
                events.append({
                    "lambda": str(lam), "lambda_float": float(lam),
                    "C_left": cl, "C_at": ca, "C_right": cr,
                    "delta": cr - cl,
                    "raw_pairs": len(root_map[lam]),
                })

    assert c0 == exact_count(steps)
    s_prime = conical_absorb(steps, k, i, j)
    c_prime = exact_count(s_prime)
    c_py, sum_b, min_b, max_b = count_blocked_slots_pure_python(s_prime, (-steps[k][0], -steps[k][1]))
    assert c_py == c_prime
    assert (n - 1) * c_prime - sum_b == c_end, f"Endpoint identity mismatch on {name}"

    print(f"=== Event Analysis: {name}, absorb k={k} -> ({i},{j}) ===")
    print(f"  candidate_roots={len(sorted_lams)}, active_events={len(events)}, point_contact_only={pt_contacts}")
    print(f"  C(0)={c0}, C(1-)={c_end}, C(s')={c_prime} (pure Python match)")
    print(f"  C(0) - C(1-) = {c0 - c_end} vs sum(b-1) = {sum_b - c_prime} (min_b={min_b}, max_b={max_b}, avg_b={sum_b/c_prime:.4f})")
    return {
        "name": name, "n": n, "k": k, "i": i, "j": j,
        "alpha": str(alpha), "beta": str(beta),
        "candidate_root_count": len(sorted_lams),
        "active_event_count": len(events),
        "point_contact_only_count": pt_contacts,
        "C_0": c0, "C_1_minus": c_end, "C_prime": c_prime,
        "loss_before_endpoint": c0 - c_end,
        "endpoint_gain_sum_b_minus_1": sum_b - c_prime,
        "min_b": min_b, "max_b": max_b, "avg_b": sum_b / c_prime,
        "T_0": str(Fraction(c0, math.factorial(n - 2))),
        "T_1_minus": str(Fraction(c_end, math.factorial(n - 2))),
        "T_prime": str(Fraction(c_prime, math.factorial(n - 3))),
        "events": events,
    }


def verify_middle_ray_fixture(name, steps):
    ord_idx = angle_order_distinct(steps)
    gp_s = is_general_position(steps)
    middles, markings = find_depth3_markings(steps, ord_idx)
    n = len(steps)
    c0 = exact_count(steps)
    T0 = Fraction(c0, math.factorial(n - 2))
    moves = []
    for pos in range(n):
        k = ord_idx[pos]
        i, j = ord_idx[(pos - 1) % n], ord_idx[(pos + 1) % n]
        s2 = conical_absorb(steps, k, i, j)
        if s2 is None:
            continue
        c2 = exact_count(s2)
        T2 = Fraction(c2, math.factorial(n - 3))
        d2 = closed_depth(s2)
        moves.append({
            "k": k, "i": i, "j": j, "is_middle_ray": (k in middles),
            "C_after": c2, "T_after": str(T2),
            "ratio": str(T2 / T0), "ratio_float": float(T2 / T0),
            "depth_after": d2, "target_gp": is_general_position(s2) if k in middles else None,
        })
    max_mid = max(Fraction(m["ratio"]) for m in moves if m["is_middle_ray"])
    max_all = max(Fraction(m["ratio"]) for m in moves)
    assert gp_s and max_mid < 1 and max_all > 1
    print(f"\n=== Middle-Ray Counterexample: {name} (n={n}, exact d=3, full GP={gp_s}) ===")
    print(f"  C(s)={c0}, T(s)={T0} ({float(T0):.6f}), markings={markings}")
    print(f"  max_middle_ratio={max_mid} ({float(max_mid):.6f}) < 1 | max_all_ratio={max_all} ({float(max_all):.6f}) > 1")
    for m in sorted(moves, key=lambda x: -x["ratio_float"]):
        tag = "  <-- UNIQUE MIDDLE RAY (FAILS)" if m["is_middle_ray"] else ""
        print(f"    k={m['k']:2d} -> ({m['i']:2d},{m['j']:2d}): C'={m['C_after']:5d}, T'={m['T_after']:10s}, ratio={m['ratio']:12s} ({m['ratio_float']:.5f}), d'={m['depth_after']}{tag}")
    return {
        "name": name, "n": n, "closed_depth": 3, "is_general_position": gp_s,
        "steps": [list(v) for v in steps], "angle_order_ccw": ord_idx,
        "depth_3_markings": markings, "middle_rays": middles,
        "C_before": c0, "T_before": str(T0),
        "max_middle_ratio": str(max_mid), "max_all_ratio": str(max_all),
        "eligible_moves": sorted(moves, key=lambda x: -x["ratio_float"]),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", type=Path, help="Optional path for all exact fixtures")
    args = parser.parse_args()
    g14 = [(-158, 1), (-182, -109), (-28, 60), (157, -99), (-131, -209), (342, 356)]
    m9 = [(-51, 23), (14, -12), (-40, 8), (174, -83), (25, -25), (446, -836), (-185, 180), (-11, 49), (-372, 696)]
    m10 = [(-30, 14), (14, -12), (-40, 8), (174, -83), (25, -25), (446, -836), (-185, 180), (-11, 49), (-372, 696), (-21, 9)]

    out = {
        "middle_ray_counterexamples": [
            verify_middle_ray_fixture("M9_gp_n9_d3", m9),
            verify_middle_ray_fixture("M10_gp_n10_d3", m10),
        ],
        "exact_deformation_events": [
            analyze_events_exact("G14_n6_d2", g14, 1, 0, 4, use_pure_python_orders=True),
            analyze_events_exact("G14_n6_d2", g14, 5, 3, 2, use_pure_python_orders=True),
            analyze_events_exact("M9_gp_n9_d3", m9, 8, 7, 6, use_pure_python_orders=False),
        ],
    }

    if args.json:
        with args.json.open("w") as stream:
            json.dump(out, stream, indent=2)
            stream.write("\n")
    print("\nAll exact assertions passed.")


if __name__ == "__main__":
    main()
