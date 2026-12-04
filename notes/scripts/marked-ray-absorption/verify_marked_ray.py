#!/usr/bin/env python3
"""Verify marked-ray fixtures, exact deformation events, and endpoint counts."""

import argparse
import ctypes
import json
import math
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction
from functools import cmp_to_key
from itertools import combinations
from pathlib import Path

_build = tempfile.TemporaryDirectory(prefix="rwd-marked-ray-")
_build_path = Path(_build.name)
_source = Path(__file__).resolve().parent
_engine = _source.parent / "intermediate-reductions"
shutil.copyfile(_engine / "rwd_ext_lib.py", _build_path / "rwd_ext_lib.py")
for source, library in [
    (_engine / "rwd_ext.c", "librwd_ext.so"),
    (_source / "exact_set_events.c", "libexact_set_events.so"),
]:
    subprocess.run([
        "cc", "-Wall", "-Wextra", "-Werror", "-O3", "-shared", "-fPIC",
        str(source), "-o", str(_build_path / library),
    ], check=True)
sys.path.insert(0, _build.name)

from rwd_ext_lib import closed_depth, conical_absorb, exact_count, min_depth_markings

_mask_lib = ctypes.CDLL(str(_build_path / "libexact_set_events.so"))
_mask_lib.exact_simple_mask.argtypes = [
    ctypes.c_int,
    ctypes.POINTER(ctypes.c_int64),
    ctypes.POINTER(ctypes.c_int64),
    ctypes.POINTER(ctypes.c_uint8),
]
_mask_lib.exact_simple_mask.restype = ctypes.c_int64


def det(a, b):
    return a[0] * b[1] - a[1] * b[0]


def in_open_cone(v, u, w):
    d = det(u, w)
    if d == 0:
        return False
    a, b = det(v, w), det(u, v)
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
        tc = Fraction(c[axis] - a[axis], da)
        td = Fraction(d[axis] - a[axis], da)
        if tc < td:
            return max(Fraction(0), tc) < min(Fraction(1), td)
        lo, hi = max(Fraction(0), td), min(Fraction(1), tc)
        return lo < hi or (lo == hi == Fraction(0) and td < Fraction(0) == tc)
    ca = (c[0] - a[0], c[1] - a[1])
    t = Fraction(det(ca, cd), denom)
    u = Fraction(det(ca, ab), denom)
    return Fraction(0) <= t < Fraction(1) and Fraction(0) <= u < Fraction(1)


def count_blocked_slots_pure_python(steps_prime, neg_sk):
    n = len(steps_prime)
    used = [False] * n
    used[0] = True
    perm = [0]
    verts = [(0, 0), steps_prime[0]]
    total_simple = 0
    sum_b = 0
    min_b, max_b = 10**9, 0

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
            b_cnt = sum(
                1 for r in range(n)
                if in_open_cone(neg_sk, steps_prime[perm[r - 1]], steps_prime[perm[r]])
            )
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
            if any(half_open_intersect_frac((px, py), (nx, ny), verts[r], verts[r + 1]) for r in range(depth)):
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


def exact_mask_bytes(steps):
    n = len(steps)
    assert 3 <= n <= 9
    assert all(sum(map(abs, axis)) < 2**61 for axis in zip(*steps))
    sx = (ctypes.c_int64 * n)(*(x for x, _ in steps))
    sy = (ctypes.c_int64 * n)(*(y for _, y in steps))
    size = math.factorial(n - 1)
    buf = (ctypes.c_uint8 * size)()
    cnt = int(_mask_lib.exact_simple_mask(n, sx, sy, buf))
    assert cnt == sum(buf) == exact_count(steps)
    return cnt, bytes(buf)


def diff_masks(b_left, b_at, b_right):
    """Given 0/1 byte arrays for S_-, S_0, S_+, return counts, gains, losses, and isolated contacts."""
    gained = 0
    lost = 0
    pt_contact = 0
    c_left = c_at = c_right = 0
    for l, a, r in zip(b_left, b_at, b_right):
        assert not a or (l and r)
        c_left += l
        c_at += a
        c_right += r
        if r and not l:
            gained += 1
        elif l and not r:
            lost += 1
        elif l and r and not a:
            pt_contact += 1
    assert c_right - c_left == gained - lost
    return c_left, c_at, c_right, gained, lost, pt_contact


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
    out = []
    for M in mks:
        ps = sorted(pos_of[x] for x in M)
        if (ps[0] + 1) % n == ps[1] and (ps[1] + 1) % n == ps[2]:
            triple = [ord_idx[ps[0]], ord_idx[ps[1]], ord_idx[ps[2]]]
        elif (ps[1] + 1) % n == ps[2] and (ps[2] + 1) % n == ps[0]:
            triple = [ord_idx[ps[1]], ord_idx[ps[2]], ord_idx[ps[0]]]
        elif (ps[2] + 1) % n == ps[0] and (ps[0] + 1) % n == ps[1]:
            triple = [ord_idx[ps[2]], ord_idx[ps[0]], ord_idx[ps[1]]]
        else:
            raise AssertionError("Non-consecutive marking")
        out.append(triple)
    return out


def candidate_critical_params(steps, k, i, j):
    ix, iy = steps[i]
    jx, jy = steps[j]
    kx, ky = steps[k]
    d = ix * jy - iy * jx
    na, nb = kx * jy - ky * jx, ix * ky - iy * kx
    if d < 0:
        d, na, nb = -d, -na, -nb
    assert d > 0 and na > 0 and nb > 0
    alpha, beta = Fraction(na, d), Fraction(nb, d)
    u = [(Fraction(x), Fraction(y)) for x, y in steps]
    v = [(Fraction(0), Fraction(0)) for _ in steps]
    v[k] = (-u[k][0], -u[k][1])
    v[i] = (alpha * u[i][0], alpha * u[i][1])
    v[j] = (beta * u[j][0], beta * u[j][1])
    n = len(steps)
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


def eval_int_at_lam(u, v, lam):
    sf = [(u[m][0] + lam * v[m][0], u[m][1] + lam * v[m][1]) for m in range(len(u))]
    L = 1
    for x, y in sf:
        L = math.lcm(L, x.denominator, y.denominator)
    pts = [(int(x * L), int(y * L)) for x, y in sf]
    g = 0
    for x, y in pts:
        g = math.gcd(g, math.gcd(abs(x), abs(y)))
    return [(x // g, y // g) for x, y in pts] if g > 1 else pts


def verify_fixture_full(name, steps):
    ord_idx = angle_order_distinct(steps)
    gp = is_general_position(steps)
    assert gp
    markings = find_depth3_markings(steps, ord_idx)
    marked_set = {x for M in markings for x in M}
    n = len(steps)
    c0 = exact_count(steps)
    T0 = Fraction(c0, math.factorial(n - 2))
    moves = []
    for pos in range(n):
        k = ord_idx[pos]
        i, j = ord_idx[(pos - 1) % n], ord_idx[(pos + 1) % n]
        s2 = conical_absorb(steps, k, i, j)
        assert s2 is not None, f"{name}: ray {k} unexpectedly ineligible at d=3!"
        c2 = exact_count(s2)
        T2 = Fraction(c2, math.factorial(n - 3))
        d2 = closed_depth(s2)
        if k in marked_set:
            assert d2 == 2 and is_general_position(s2)
        moves.append({
            "k": k, "i": i, "j": j,
            "in_min_marking": (k in marked_set),
            "C_after": c2, "T_after": str(T2),
            "ratio": str(Fraction((n - 2) * c2, c0)),
            "ratio_float": float(Fraction((n - 2) * c2, c0)),
            "depth_after": d2,
        })
    max_marked = max(Fraction(m["ratio"]) for m in moves if m["in_min_marking"])
    max_all = max(Fraction(m["ratio"]) for m in moves)
    print(f"=== {name} (n={n}, exact d=3, GP={gp}, all {n} rays eligible) ===")
    print(f"  C(s)={c0}, T(s)={T0} ({float(T0):.6f}), markings={markings}")
    print(f"  max_marked_ratio={max_marked} ({float(max_marked):.6f}) | max_all_ratio={max_all} ({float(max_all):.6f})")
    return {
        "name": name, "n": n, "closed_depth": 3, "is_general_position": gp,
        "steps": [list(v) for v in steps], "angle_order_ccw": ord_idx,
        "depth_3_markings": markings, "C_before": c0, "T_before": str(T0),
        "max_marked_ratio": str(max_marked), "max_all_ratio": str(max_all),
        "eligible_moves": sorted(moves, key=lambda x: -x["ratio_float"]),
    }


def set_level_marking_comparison(name, steps):
    ord_idx = angle_order_distinct(steps)
    markings = find_depth3_markings(steps, ord_idx)
    assert len(markings) == 1
    triple = markings[0]
    n = len(steps)
    pos_of = {idx: p for p, idx in enumerate(ord_idx)}
    c0, mask0 = exact_mask_bytes(steps)
    assert c0 == exact_count(steps)
    print(f"\n=== Exact Set-Level Deformation Comparison across M={triple} on {name} ===")
    ray_records = []
    for role, k in zip(["outer_CW", "middle", "outer_CCW"], triple):
        p = pos_of[k]
        i, j = ord_idx[(p - 1) % n], ord_idx[(p + 1) % n]
        sorted_lams, root_map, u, v, alpha, beta = candidate_critical_params(steps, k, i, j)
        bounds = [Fraction(0)] + sorted_lams + [Fraction(1)]
        mid_masks = []
        for r in range(len(bounds) - 1):
            m_lam = simplest_rational_between(bounds[r], bounds[r + 1])
            _, bm = exact_mask_bytes(eval_int_at_lam(u, v, m_lam))
            mid_masks.append(bm)
        assert mid_masks[0] == mask0

        total_G = total_L = total_P = 0
        net_change_events = 0
        set_change_events = 0
        coincident_events = []
        for idx, lam in enumerate(sorted_lams):
            _, b_at = exact_mask_bytes(eval_int_at_lam(u, v, lam))
            cl, ca, cr, G, L, P = diff_masks(mid_masks[idx], b_at, mid_masks[idx + 1])
            total_G += G
            total_L += L
            total_P += P
            if G > 0 or L > 0 or P > 0:
                set_change_events += 1
            if cl != cr:
                net_change_events += 1
            elif G > 0:
                print(f"    zero-net swap at {lam}: {G} gained, {L} lost")
            if len(root_map[lam]) > 2:
                coincident_events.append({
                    "lambda": str(lam), "lambda_float": float(lam),
                    "raw_pairs": len(root_map[lam]),
                    "C_left": cl, "C_at": ca, "C_right": cr,
                    "set_gained": G, "set_lost": L, "point_contact_only": P,
                })

        c_end = sum(mid_masks[-1])
        assert c0 + total_G - total_L == c_end
        s_prime = conical_absorb(steps, k, i, j)
        c_prime = exact_count(s_prime)
        c_py, sum_b, min_b, max_b = count_blocked_slots_pure_python(s_prime, (-steps[k][0], -steps[k][1]))
        assert c_py == c_prime
        assert (n - 1) * c_prime - sum_b == c_end

        loss = c0 - c_end
        gain = sum_b - c_prime
        ratio = Fraction((n - 2) * c_prime, c0)
        print(f"  {role:9s} k={k}->({i},{j}): roots={len(sorted_lams):3d}, set_events={set_change_events:2d} (net_events={net_change_events:2d}), "
              f"set_G=+{total_G}, set_L=-{total_L}, P={total_P} | loss={loss:+5d}, endpoint_gain={gain:4d} (avg_b={sum_b/c_prime:.3f}), ratio={ratio} ({float(ratio):.5f})")
        for ce in coincident_events:
            print(f"    [coincident root] lam={ce['lambda']} ({ce['lambda_float']:.6f}), raw_pairs={ce['raw_pairs']}: "
                  f"C-={ce['C_left']}, C(lam)={ce['C_at']}, C+={ce['C_right']}, G=+{ce['set_gained']}, L=-{ce['set_lost']}, P={ce['point_contact_only']}")
        ray_records.append({
            "role": role, "k": k, "i": i, "j": j,
            "alpha": str(alpha), "beta": str(beta),
            "candidate_roots": len(sorted_lams),
            "set_change_events": set_change_events,
            "net_count_change_events": net_change_events,
            "total_set_gained": total_G, "total_set_lost": total_L,
            "total_point_contacts": total_P,
            "C_0": c0, "C_1_minus": c_end, "C_prime": c_prime,
            "loss_before_endpoint": loss,
            "endpoint_gain_sum_b_minus_1": gain,
            "min_b": min_b, "max_b": max_b, "avg_b": sum_b / c_prime,
            "ratio": str(ratio), "ratio_float": float(ratio),
            "coincident_roots_gt2_pairs": coincident_events,
        })
    return {"name": name, "marking": triple, "rays": ray_records}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", type=Path, help="save generated exact fixture records")
    args = parser.parse_args()
    m9 = [(-51, 23), (14, -12), (-40, 8), (174, -83), (25, -25), (446, -836), (-185, 180), (-11, 49), (-372, 696)]
    m10 = [(-30, 14), (14, -12), (-40, 8), (174, -83), (25, -25), (446, -836), (-185, 180), (-11, 49), (-372, 696), (-21, 9)]
    u9 = [(-22, 0), (17, -17), (-18, 7), (137, -59), (30, -13), (186, -366), (-183, 172), (-31, 46), (-116, 230)]
    u9_2 = [(388, 390), (115, 441), (-303, 829), (-631, -663), (0, -3), (618, -864), (-134, -54), (22, -18), (-75, -58)]

    out = {
        "fixtures": [
            verify_fixture_full("M9_repro", m9),
            verify_fixture_full("M10_repro", m10),
            verify_fixture_full("U9_sharpest", u9),
            verify_fixture_full("U9_unique", u9_2),
        ],
        "set_level_comparisons": [
            set_level_marking_comparison("M9", m9),
            set_level_marking_comparison("U9_sharpest", u9),
        ],
    }

    expected = [(5404, "248/193"), (39560, "6948/4945"), (5350, "644/535"), (5332, "1631/1333")]
    assert [(f["C_before"], f["max_marked_ratio"]) for f in out["fixtures"]] == expected
    rays = [ray for case in out["set_level_comparisons"] for ray in case["rays"]]
    assert [(r["set_change_events"], r["net_count_change_events"]) for r in rays] == [
        (20, 20), (43, 43), (45, 44), (34, 34), (24, 23), (56, 55),
    ]
    assert all(ray["total_point_contacts"] == 0 for ray in rays)
    if args.json is not None:
        args.json.write_text(json.dumps(out, indent=2) + "\n")
    print("\nAll exact assertions passed.")


if __name__ == "__main__":
    main()
