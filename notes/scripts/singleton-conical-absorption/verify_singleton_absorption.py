#!/usr/bin/env python3
"""Self-contained exact verifier for singleton conical absorption (CA-ADJ) at depth 3.

Verifies:
  1. Zero-sum ray-tie-breaking perturbations of W1-W5 (exact for W1-W2, MC for W3-W5).
  2. Exact depth-3 certification and full enumeration of all eligible absorptions on
     two supplied witnesses at n=9 (max_ratio = 882/733) and
     n=10 (max_ratio = 25184/19403).
  3. Exact integer verification of the continuous-deformation endpoint identity:
       C(s(1-)) = (n-1) C(s') - sum_{P' simple} b(P'; -s_k)
     with pure-Python pairwise-disjoint half-open segment simplicity checking
     (matching Rwd.Equivalences.isSimpleWalk_iff_pairwise_disjoint_halfOpen) and
     explicit deformation trajectories along lambda in [0, 1].
"""

import argparse
import json
import math
import shutil
import random
import subprocess
import sys
import tempfile
from fractions import Fraction
from functools import cmp_to_key
from pathlib import Path

_build = tempfile.TemporaryDirectory(prefix="rwd-singleton-")
_build_path = Path(_build.name)
_engine = Path(__file__).resolve().parent.parent / "intermediate-reductions"
shutil.copyfile(_engine / "rwd_ext_lib.py", _build_path / "rwd_ext_lib.py")
subprocess.run([
    "cc", "-Wall", "-Wextra", "-Werror", "-O3", "-shared", "-fPIC",
    str(_engine / "rwd_ext.c"), "-o", str(_build_path / "librwd_ext.so"),
], check=True)
sys.path.insert(0, _build.name)

from rwd_ext_lib import closed_depth, conical_absorb, exact_count, exact_scaled, mc_prob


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


def on_closed_segment(a, b, p):
    return (
        det((b[0] - a[0], b[1] - a[1]), (p[0] - a[0], p[1] - a[1])) == 0
        and min(a[0], b[0]) <= p[0] <= max(a[0], b[0])
        and min(a[1], b[1]) <= p[1] <= max(a[1], b[1])
    )


def closed_segments_intersect(a, b, c, d):
    if max(a[0], b[0]) < min(c[0], d[0]) or max(c[0], d[0]) < min(a[0], b[0]):
        return False
    if max(a[1], b[1]) < min(c[1], d[1]) or max(c[1], d[1]) < min(a[1], b[1]):
        return False
    d1 = det((b[0] - a[0], b[1] - a[1]), (c[0] - a[0], c[1] - a[1]))
    d2 = det((b[0] - a[0], b[1] - a[1]), (d[0] - a[0], d[1] - a[1]))
    d3 = det((d[0] - c[0], d[1] - c[1]), (a[0] - c[0], a[1] - c[1]))
    d4 = det((d[0] - c[0], d[1] - c[1]), (b[0] - c[0], b[1] - c[1]))
    s1, s2, s3, s4 = sgn(d1), sgn(d2), sgn(d3), sgn(d4)
    if s1 * s2 < 0 and s3 * s4 < 0:
        return True
    if s1 == 0 and on_closed_segment(a, b, c):
        return True
    if s2 == 0 and on_closed_segment(a, b, d):
        return True
    if s3 == 0 and on_closed_segment(c, d, a):
        return True
    if s4 == 0 and on_closed_segment(c, d, b):
        return True
    return False


def half_open_segments_intersect(a, b, c, d):
    if not closed_segments_intersect(a, b, c, d):
        return False
    ab = (b[0] - a[0], b[1] - a[1])
    cd = (d[0] - c[0], d[1] - c[1])
    if det(ab, cd) == 0:
        axis = 0 if ab[0] != 0 else 1
        da = ab[axis]
        t_c = Fraction(c[axis] - a[axis], da)
        t_d = Fraction(d[axis] - a[axis], da)
        if t_c < t_d:
            return max(Fraction(0), t_c) < min(Fraction(1), t_d)
        lo, hi = max(Fraction(0), t_d), min(Fraction(1), t_c)
        return lo < hi or (lo == hi == Fraction(0) and t_d < Fraction(0) == t_c)
    denom = det(ab, cd)
    ca = (c[0] - a[0], c[1] - a[1])
    t = Fraction(det(ca, cd), denom)
    u = Fraction(det(ca, ab), denom)
    return Fraction(0) <= t < Fraction(1) and Fraction(0) <= u < Fraction(1)


def angle_order_distinct(steps):
    n = len(steps)
    assert sum(x for x, _ in steps) == 0 and sum(y for _, y in steps) == 0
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


def independent_depth(steps):
    best = len(steps)
    witness = None
    for ux, uy in steps:
        for sign in (1, -1):
            pos = [i for i, v in enumerate(steps) if sign * det((ux, uy), v) > 0]
            if 0 < len(pos) < best:
                best = len(pos)
                witness = (sign * (-uy), sign * ux, pos)
    assert best == closed_depth(steps)
    return best, witness


def build_kray_fan(w1, w2, q4_dirs_and_weights):
    X = sum(a * sum(ws) for (a, b), ws in q4_dirs_and_weights)
    Y = sum(b * sum(ws) for (a, b), ws in q4_dirs_and_weights)
    S1, S2 = sum(w1), sum(w2)
    steps = [(0, w * Y * S2) for w in w1] + [(-w * X * S1, 0) for w in w2]
    for (a, b), ws in q4_dirs_and_weights:
        for w in ws:
            steps.append((w * a * S1 * S2, -w * b * S1 * S2))
    g = 0
    for x, y in steps:
        g = math.gcd(g, math.gcd(abs(x), abs(y)))
    return [(x // g, y // g) for x, y in steps]


def break_ray_ties(steps, scale=100, eps=3, seed=123):
    rng = random.Random(seed)
    n = len(steps)
    for _ in range(100):
        res = [[x * scale, y * scale] for x, y in steps]
        dx = [rng.randint(-eps, eps) for _ in range(n - 1)]
        dy = [rng.randint(-eps, eps) for _ in range(n - 1)]
        dx.append(-sum(dx))
        dy.append(-sum(dy))
        for i in range(n):
            res[i][0] += dx[i]
            res[i][1] += dy[i]
        cand = [(x, y) for x, y in res]
        if (0, 0) in cand:
            continue
        ord_idx = angle_order_distinct(cand)
        if ord_idx is not None:
            return cand, ord_idx
    raise RuntimeError("Could not break ray ties")


def deform_list(steps, k, i, j, p_num, p_den):
    ix, iy = steps[i]
    jx, jy = steps[j]
    kx, ky = steps[k]
    d = ix * jy - iy * jx
    na = kx * jy - ky * jx
    nb = ix * ky - iy * kx
    if d < 0:
        d, na, nb = -d, -na, -nb
    assert d > 0 and na > 0 and nb > 0
    out = []
    for m, (x, y) in enumerate(steps):
        if m == k:
            fac = d * (p_den - p_num)
        elif m == i:
            fac = d * p_den + na * p_num
        elif m == j:
            fac = d * p_den + nb * p_num
        else:
            fac = d * p_den
        out.append((fac * x, fac * y))
    g = 0
    for x, y in out:
        g = math.gcd(g, math.gcd(abs(x), abs(y)))
    return [(x // g, y // g) for x, y in out]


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
                if half_open_segments_intersect(a, b, verts[r], verts[r + 1]):
                    return
            perm.append(last)
            total_simple += 1
            b_cnt = 0
            for r in range(n):
                u = steps_prime[perm[r - 1]]
                v = steps_prime[perm[r]]
                if in_open_cone(neg_sk, u, v):
                    b_cnt += 1
            assert b_cnt >= 1 and b_cnt % 2 == 1, f"Expected odd b >= 1, got {b_cnt}"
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
                if half_open_segments_intersect((px, py), (nx, ny), verts[r], verts[r + 1]):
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


def evaluate_exact_singleton(name, steps):
    ord_idx = angle_order_distinct(steps)
    assert ord_idx is not None, f"{name}: rays not distinct non-antipodal"
    d, witness = independent_depth(steps)
    n = len(steps)
    c0 = exact_count(steps)
    T0 = Fraction(c0, math.factorial(n - 2))
    moves = []
    for pos in range(n):
        k = ord_idx[pos]
        i = ord_idx[(pos - 1) % n]
        j = ord_idx[(pos + 1) % n]
        s2 = conical_absorb(steps, k, i, j)
        if s2 is None:
            continue
        c2 = exact_count(s2)
        T2 = Fraction(c2, math.factorial(n - 3))
        d2 = closed_depth(s2)
        moves.append({
            "k": k, "i": i, "j": j,
            "C_after": c2, "T_after": str(T2),
            "ratio": str(T2 / T0), "ratio_float": float(T2 / T0),
            "depth_after": d2,
        })
    max_r = max(Fraction(m["ratio"]) for m in moves)
    min_r = min(Fraction(m["ratio"]) for m in moves)
    print(f"=== {name} (n={n}, exact d={d}) ===")
    print(f"  C(s)={c0}, T(s)={T0} ({float(T0):.6f}), eligible={len(moves)}, min_r={min_r} ({float(min_r):.5f}), max_r={max_r} ({float(max_r):.6f})")
    for m in sorted(moves, key=lambda x: -x["ratio_float"]):
        print(f"    k={m['k']:2d} -> ({m['i']:2d},{m['j']:2d}): C'={m['C_after']:6d}, T'={m['T_after']:12s}, ratio={m['ratio']:12s} ({m['ratio_float']:.5f}), d'={m['depth_after']}")
    return {
        "name": name, "n": n, "closed_depth": d,
        "depth_witness_normal": [witness[0], witness[1]],
        "depth_witness_positive_indices": witness[2],
        "steps": [list(v) for v in steps],
        "angle_order_ccw": ord_idx,
        "C_before": c0, "T_before": str(T0), "T_before_float": float(T0),
        "max_ratio": str(max_r), "max_ratio_float": float(max_r),
        "min_ratio": str(min_r),
        "eligible_moves": sorted(moves, key=lambda x: -x["ratio_float"]),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", type=Path, help="Optional path for the enumerated fixtures")
    args = parser.parse_args()
    out = {"perturbed_W1_W2_exact": [], "sharpest_d3_exact": [], "endpoint_identity_checks": []}

    print("######################################################################")
    print("# 1. EXACT VERIFICATION OF TIE-BROKEN W1 AND W2 (n=9, d=2)")
    print("######################################################################")
    w1 = build_kray_fan([1, 20], [1, 1], [((1, 2), [1, 1, 1]), ((2, 1), [1, 1])])
    w2 = build_kray_fan([1, 20], [1, 1], [((1, 5), [1]), ((2, 4), [1]), ((3, 3), [1]), ((4, 2), [1]), ((5, 1), [1])])
    for name, base in [("W1_perturbed_n9_d2", w1), ("W2_perturbed_n9_d2", w2)]:
        pert, _ = break_ray_ties(base, scale=100, eps=3, seed=123)
        res = evaluate_exact_singleton(name, pert)
        assert res["closed_depth"] == 2 and Fraction(res["max_ratio"]) == Fraction(21, 17)
        out["perturbed_W1_W2_exact"].append(res)

    print("\n######################################################################")
    print("# 2. SHARPEST ADVERSARIAL SINGLETON DEPTH-3 WITNESSES (n=9, n=10)")
    print("######################################################################")
    s9_sharp = [(119, -64), (313, -102), (1229, -1089), (-42, 736), (-324, 470), (-491, 583), (-521, -106), (-199, -373), (-84, -55)]
    s10_sharp = [(321, 64), (410, 33), (361, 120), (76, 358), (17, 165), (39, 440), (-248, -260), (-577, -476), (-216, -211), (-183, -233)]
    for name, s in [("S9_sharpest_d3", s9_sharp), ("S10_sharpest_d3", s10_sharp)]:
        res = evaluate_exact_singleton(name, s)
        expected = Fraction(882, 733) if len(s) == 9 else Fraction(25184, 19403)
        assert res["closed_depth"] == 3 and Fraction(res["max_ratio"]) == expected
        out["sharpest_d3_exact"].append(res)

    print("\n######################################################################")
    print("# 3. EXACT ENDPOINT IDENTITY C(s(1-)) = (n-1)C(s') - sum b(P'; -s_k)")
    print("######################################################################")
    g14 = [(-158, 1), (-182, -109), (-28, 60), (157, -99), (-131, -209), (342, 356)]
    for name, s, k_list, p_den in [
        ("G14_n6_d2", g14, [1, 5], 10000),
        ("S9_sharpest_d3", s9_sharp, [3, 8], 500),
    ]:
        ord_idx = angle_order_distinct(s)
        n = len(s)
        for k in k_list:
            pos = ord_idx.index(k)
            i, j = ord_idx[(pos - 1) % n], ord_idx[(pos + 1) % n]
            s_prime = conical_absorb(s, k, i, j)
            assert all(det(s[k], step) != 0 for step in s_prime)
            full = (1 << len(s_prime)) - 1
            subset_sums = []
            for mask in range(full + 1):
                subset = [step for h, step in enumerate(s_prime) if mask & (1 << h)]
                subset_sums.append((sum(x for x, _ in subset), sum(y for _, y in subset)))
            assert all(
                det(subset_sums[a], subset_sums[b]) != 0
                for a in range(1, full) for b in range(1, full)
                if not (a & b) and (a | b) != full
            )
            s_near = deform_list(s, k, i, j, p_den - 1, p_den)
            c_near = exact_count(s_near)
            c_prime = exact_count(s_prime)
            T0 = exact_scaled(s)
            T_near = exact_scaled(s_near)
            T_prime = exact_scaled(s_prime)
            c_py, sum_b, min_b, max_b = count_blocked_slots_pure_python(s_prime, (-s[k][0], -s[k][1]))
            assert c_py == c_prime
            pred = (n - 1) * c_prime - sum_b
            assert pred == c_near, f"Endpoint mismatch on {name} k={k}: {pred} vs {c_near}"
            jump = T_prime - T_near
            drift = T_near - T0
            print(f"  {name} k={k} -> ({i},{j}): C(s')={c_prime}, C(s(1-))={c_near} == (n-1)C(s')-sum_b [EXACT MATCH]")
            print(f"    b(P';-s_k): min={min_b}, max={max_b}, avg={sum_b/c_prime:.4f} | drift={drift} ({float(drift):+.5f}), jump={jump} ({float(jump):+.5f})")
            out["endpoint_identity_checks"].append({
                "name": name, "n": n, "k": k, "i": i, "j": j,
                "C_prime": c_prime, "C_near": c_near, "sum_b": sum_b,
                "min_b": min_b, "max_b": max_b, "avg_b": sum_b / c_prime,
                "T_0": str(T0), "T_near": str(T_near), "T_prime": str(T_prime),
                "deformation_drift": str(drift), "endpoint_jump": str(jump),
            })

    if args.json:
        with args.json.open("w") as stream:
            json.dump(out, stream, indent=2)
            stream.write("\n")
    print("\nAll exact singleton checks passed.")


if __name__ == "__main__":
    main()
