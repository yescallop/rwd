#!/usr/bin/env python3
"""Self-contained exact verifier for conical-absorption counterexamples W1-W5
and reproduction of prescribed-ray fixture G14.

Independently checks:
  1. Zero-sum, nonzero steps, distinct ray grouping, and absence of antipodal pairs.
  2. Closed Tukey depth (directly from the definition HasClosedDepth).
  3. Simplicity-count convention C(s) and T(s) = C(s)/(n-2)! = (n-1)p(s), via:
     - 100% pure-Python exact pairwise-disjoint half-open segment check
       (matching Rwd.Equivalences.isSimpleWalk_iff_pairwise_disjoint_halfOpen)
       for G14 and W1–W3, including all their post-absorption lists;
     - Multiset-symmetry exact C enumeration (libexact_multiset.so) for all
       fixtures W1-W5, cross-checked exhaustively on G14 and W1–W3. For W4 and W5 a
       sample of 5,000 Python counts checks the exact C probabilities.
  4. Exhaustive enumeration of EVERY eligible ray and EVERY eligible triple of
     labels (k, i, j) for each counterexample W1-W5.
  5. Verification of the weaker reduction (CA + Same-Ray Merge) on W1-W5.
"""

import argparse
import ctypes
import json
import math
import random
import subprocess
import tempfile
from collections import Counter
from fractions import Fraction
from functools import cmp_to_key
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
_build_dir = tempfile.TemporaryDirectory(prefix="rwd-absorption-")
LIB_PATH = Path(_build_dir.name) / "libexact_multiset.so"
subprocess.run([
    "cc", "-Wall", "-Wextra", "-Werror", "-O3", "-shared", "-fPIC",
    str(SCRIPT_DIR / "exact_multiset.c"), "-o", str(LIB_PATH),
], check=True)

_ms_lib = ctypes.CDLL(str(LIB_PATH))
_ms_lib.exact_simple_words.argtypes = [
    ctypes.c_int,
    ctypes.c_int,
    ctypes.POINTER(ctypes.c_int64),
    ctypes.POINTER(ctypes.c_int64),
    ctypes.POINTER(ctypes.c_int),
    ctypes.c_int,
]
_ms_lib.exact_simple_words.restype = ctypes.c_int64


# ---------------------------------------------------------------------------
# Independent pure-Python geometry, depth, and simplicity verifier
# ---------------------------------------------------------------------------

def det(a, b):
    return a[0] * b[1] - a[1] * b[0]


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1]


def sgn(v):
    return (v > 0) - (v < 0)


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
    """Exact check whether [a, b) and [c, d) intersect (assuming a != b, c != d)."""
    if not closed_segments_intersect(a, b, c, d):
        return False
    # Check if they are collinear
    ab = (b[0] - a[0], b[1] - a[1])
    cd = (d[0] - c[0], d[1] - c[1])
    if det(ab, cd) == 0:
        # Collinear: project onto coordinate with nonzero ab span
        axis = 0 if ab[0] != 0 else 1
        # Parameterize [a, b) as t in [0, 1) along ab
        da = ab[axis]
        # Endpoints of [c, d) in ab-parameter t = (p - a)/da
        t_c = Fraction(c[axis] - a[axis], da)
        t_d = Fraction(d[axis] - a[axis], da)
        # Half-open [c, d) corresponds to [t_c, t_d) if t_c < t_d else (t_d, t_c]
        if t_c < t_d:
            # Intersection of [0, 1) and [t_c, t_d) is [max(0, t_c), min(1, t_d))
            return max(Fraction(0), t_c) < min(Fraction(1), t_d)
        else:
            # Intersection of [0, 1) and (t_d, t_c]
            lo = max(Fraction(0), t_d)
            hi = min(Fraction(1), t_c)
            if lo < hi:
                return True
            if lo == hi:
                # Only possible if lo == 0 and t_d < 0 <= t_c (already lo < hi)
                # or lo == hi == 0 with 0 in (t_d, t_c], i.e., t_d < 0 == t_c
                return lo == Fraction(0) and t_d < Fraction(0) == t_c
            return False
    # Non-collinear: unique intersection point of lines ab and cd
    # a + t*ab = c + u*cd => t = det(c - a, cd) / det(ab, cd), u = det(c - a, ab) / det(ab, cd)
    denom = det(ab, cd)
    ca = (c[0] - a[0], c[1] - a[1])
    t = Fraction(det(ca, cd), denom)
    u = Fraction(det(ca, ab), denom)
    return Fraction(0) <= t < Fraction(1) and Fraction(0) <= u < Fraction(1)


def is_simple_walk_pure_python(ordered_steps):
    """Independent check of Rwd.Equivalences.isSimpleWalk_iff_pairwise_disjoint_halfOpen."""
    n = len(ordered_steps)
    verts = [(0, 0)]
    for dx, dy in ordered_steps:
        verts.append((verts[-1][0] + dx, verts[-1][1] + dy))
    assert verts[-1] == (0, 0), "Walk is not closed"
    for i in range(n):
        for j in range(i + 1, n):
            if half_open_segments_intersect(verts[i], verts[i + 1], verts[j], verts[j + 1]):
                return False
    return True


def exact_count_pure_python(steps):
    """Exact count of simple oriented cyclic orders (label 0 fixed) in pure Python
    using multiset DFS + independent half_open_segments_intersect."""
    n = len(steps)
    cnt = Counter(steps)
    types = list(cnt.keys())
    counts = [cnt[t] for t in types]
    m = len(types)
    first_type = min(range(m), key=lambda idx: counts[idx])
    rem = list(counts)
    rem[first_type] -= 1
    verts = [(0, 0), types[first_type]]
    simple_words = 0

    def dfs(depth):
        nonlocal simple_words
        if depth == n - 1:
            # Check final closing segment [verts[-1], (0, 0)) against all earlier [verts[j], verts[j+1))
            a, b = verts[-1], (0, 0)
            for j in range(n - 1):
                if half_open_segments_intersect(a, b, verts[j], verts[j + 1]):
                    return
            simple_words += 1
            return
        px, py = verts[-1]
        for t in range(m):
            if rem[t] == 0:
                continue
            dx, dy = types[t]
            nx, ny = px + dx, py + dy
            bad = False
            for j in range(depth):
                if half_open_segments_intersect((px, py), (nx, ny), verts[j], verts[j + 1]):
                    bad = True
                    break
            if bad:
                continue
            rem[t] -= 1
            verts.append((nx, ny))
            dfs(depth + 1)
            verts.pop()
            rem[t] += 1

    dfs(1)
    mult = 1
    for idx, c in enumerate(counts):
        c_rem = c - 1 if idx == first_type else c
        mult *= math.factorial(c_rem)
    return simple_words * mult


def exact_count_c(steps):
    n = len(steps)
    # These limits suffice for the fixed fixtures and the exploratory scan.
    # They bound the word count and prevent overflow in 128-bit geometry.
    assert 3 <= n <= 21
    assert all(abs(v) < 2**55 for point in steps for v in point)
    assert all(step != (0, 0) for step in steps)
    assert all(sum(coords) == 0 for coords in zip(*steps))
    cnt = Counter(steps)
    types = list(cnt.keys())
    counts = [cnt[t] for t in types]
    m = len(types)
    first_type = min(range(m), key=lambda idx: counts[idx])
    tx = (ctypes.c_int64 * m)(*(t[0] for t in types))
    ty = (ctypes.c_int64 * m)(*(t[1] for t in types))
    cc = (ctypes.c_int * m)(*counts)
    words = int(_ms_lib.exact_simple_words(n, m, tx, ty, cc, first_type))
    mult = 1
    for idx, c in enumerate(counts):
        c_rem = c - 1 if idx == first_type else c
        mult *= math.factorial(c_rem)
    return words * mult


def group_rays(steps):
    rays = []
    for idx, v in enumerate(steps):
        placed = False
        for r in rays:
            u = steps[r[0]]
            if det(u, v) == 0 and dot(u, v) > 0:
                r.append(idx)
                placed = True
                break
        if not placed:
            rays.append([idx])

    def cmp_ray(r1, r2):
        x, y = steps[r1[0]]
        u, v = steps[r2[0]]
        h1 = y > 0 or (y == 0 and x > 0)
        h2 = v > 0 or (v == 0 and u > 0)
        if h1 != h2:
            return -1 if h1 else 1
        c = x * v - y * u
        return (c < 0) - (c > 0)

    rays.sort(key=cmp_to_key(cmp_ray))
    return rays


def has_antipodal(steps, rays):
    K = len(rays)
    for a in range(K):
        for b in range(a + 1, K):
            u, v = steps[rays[a][0]], steps[rays[b][0]]
            if det(u, v) == 0 and dot(u, v) < 0:
                return True
    return False


def independent_closed_depth(steps):
    """Independently compute closed Tukey depth directly from HasClosedDepth:
    min_{ell != 0, exists i: ell(s_i) > 0} #{i : ell(s_i) > 0}.
    For non-collinear zero-sum lists, every minimal open half-plane is achieved
    by a boundary line through some ray; we also check all ray-boundary lines
    and slight rotations in both directions."""
    rays = group_rays(steps)
    K = len(rays)
    best = len(steps)
    witness = None
    for r in rays:
        ux, uy = steps[r[0]]
        # Normal (-uy, ux) gives ell(v) = det(u, v)
        for sign in (1, -1):
            pos = [i for i, v in enumerate(steps) if sign * det((ux, uy), v) > 0]
            if 0 < len(pos) < best:
                best = len(pos)
                witness = (sign * (-uy), sign * ux, pos)
    # Also check strict half-planes with boundary between every adjacent pair of rays
    # (confirming no open half-plane achieves a smaller nonzero count)
    for m in range(K):
        u = steps[rays[m][0]]
        v = steps[rays[(m + 1) % K][0]]
        # A vector strictly between u and v in CCW order: normalize roughly
        # Just test a few bisector-like directions
        lu = math.isqrt(u[0] * u[0] + u[1] * u[1]) + 1
        lv = math.isqrt(v[0] * v[0] + v[1] * v[1]) + 1
        mid = (u[0] * lv + v[0] * lu, u[1] * lv + v[1] * lu)
        if mid != (0, 0):
            for sign in (1, -1):
                pos = [i for i, w in enumerate(steps) if sign * det(mid, w) > 0]
                if 0 < len(pos) < best:
                    best = len(pos)
                    witness = (sign * (-mid[1]), sign * mid[0], pos)
    return best, witness


def conical_absorb_exact(steps, k, i, j):
    ix, iy = steps[i]
    jx, jy = steps[j]
    kx, ky = steps[k]
    d = ix * jy - iy * jx
    if d == 0:
        return None, None, None
    na = kx * jy - ky * jx
    nb = ix * ky - iy * kx
    if d < 0:
        d, na, nb = -d, -na, -nb
    if na <= 0 or nb <= 0:
        return None, None, None
    alpha = Fraction(na, d)
    beta = Fraction(nb, d)
    new_steps = []
    for m, (x, y) in enumerate(steps):
        if m == k:
            continue
        if m == i:
            new_steps.append(((d + na) * x, (d + na) * y))
        elif m == j:
            new_steps.append(((d + nb) * x, (d + nb) * y))
        else:
            new_steps.append((d * x, d * y))
    g = 0
    for x, y in new_steps:
        g = math.gcd(g, math.gcd(abs(x), abs(y)))
    if g > 1:
        new_steps = [(x // g, y // g) for x, y in new_steps]
    return new_steps, alpha, beta


def same_ray_merge(steps, i, j):
    nx = steps[i][0] + steps[j][0]
    ny = steps[i][1] + steps[j][1]
    res = [steps[m] for m in range(len(steps)) if m != i and m != j]
    res.append((nx, ny))
    return res


def build_kray_fan(w1, w2, q4_dirs_and_weights):
    X = sum(a * sum(ws) for (a, b), ws in q4_dirs_and_weights)
    Y = sum(b * sum(ws) for (a, b), ws in q4_dirs_and_weights)
    S1 = sum(w1)
    S2 = sum(w2)
    steps = []
    for w in w1:
        steps.append((0, w * Y * S2))
    for w in w2:
        steps.append((-w * X * S1, 0))
    for (a, b), ws in q4_dirs_and_weights:
        for w in ws:
            steps.append((w * a * S1 * S2, -w * b * S1 * S2))
    g = 0
    for x, y in steps:
        g = math.gcd(g, math.gcd(abs(x), abs(y)))
    if g > 1:
        steps = [(x // g, y // g) for x, y in steps]
    return steps


def verify_fixture(name, steps, full_pure_python=False, spot_check_samples=5000):
    n = len(steps)
    assert (0, 0) not in steps, f"{name}: zero step"
    assert sum(x for x, _ in steps) == 0 and sum(y for _, y in steps) == 0, f"{name}: nonzero sum"
    rays = group_rays(steps)
    K = len(rays)
    assert K >= 4, f"{name}: K={K} < 4"
    assert not has_antipodal(steps, rays), f"{name}: antipodal pair present"

    d, witness = independent_closed_depth(steps)
    c0_c = exact_count_c(steps)
    if full_pure_python:
        c0_py = exact_count_pure_python(steps)
        assert c0_c == c0_py, f"{name}: C/Python mismatch {c0_c} vs {c0_py}"
        verify_mode = "full_pure_python_and_C"
    else:
        # Compare the exact probability with a Python sample on larger fixtures.
        rng = random.Random(20261204 + n + K)
        # Also verify pure-Python simplicity on random permutations
        py_hits = 0
        for _ in range(spot_check_samples):
            perm = list(steps[1:])
            rng.shuffle(perm)
            if is_simple_walk_pure_python([steps[0]] + perm):
                py_hits += 1
        p_exact = c0_c / math.factorial(n - 1)
        p_mc = py_hits / spot_check_samples
        se = math.sqrt(p_exact * (1 - p_exact) / spot_check_samples)
        assert abs(p_mc - p_exact) <= 4.5 * se + 1e-9, (
            f"{name}: pure-Python MC spot-check {p_mc:.5f} disagrees with exact {p_exact:.5f} (se={se:.5f})"
        )
        verify_mode = f"exact_C_multiset_plus_pure_python_spotcheck({spot_check_samples}, z={abs(p_mc-p_exact)/se:.2f})"

    T0 = Fraction(c0_c, math.factorial(n - 2))

    # Enumerate EVERY eligible ray and EVERY eligible triple of labels (k, i, j)
    eligible_rays = []
    all_triples = []
    cache = {}
    for m in range(K):
        rm = rays[m]
        rp = rays[(m - 1) % K]
        rn = rays[(m + 1) % K]
        u, v, w = steps[rp[0]], steps[rn[0]], steps[rm[0]]
        if det(u, v) <= 0 or det(w, v) <= 0 or det(u, w) <= 0:
            continue
        eligible_rays.append(m)
        for k in rm:
            for i in rp:
                for j in rn:
                    key = (m, steps[k], steps[i], steps[j])
                    if key not in cache:
                        s2, alpha, beta = conical_absorb_exact(steps, k, i, j)
                        assert s2 is not None
                        c2 = exact_count_c(s2)
                        if full_pure_python:
                            c2_py = exact_count_pure_python(s2)
                            assert c2 == c2_py
                        T2 = Fraction(c2, math.factorial(len(s2) - 2))
                        d2, _ = independent_closed_depth(s2)
                        assert d2 <= d
                        cache[key] = (s2, alpha, beta, c2, T2, T2 / T0, d2)
                    s2, alpha, beta, c2, T2, rat, d2 = cache[key]
                    all_triples.append({
                        "ray_index": m,
                        "k": k, "i": i, "j": j,
                        "s_k": list(steps[k]), "s_i": list(steps[i]), "s_j": list(steps[j]),
                        "alpha": str(alpha), "beta": str(beta),
                        "C_after": c2,
                        "T_after": str(T2),
                        "ratio": str(rat),
                        "ratio_float": float(rat),
                        "depth_after": d2,
                    })

    max_ratio = max(Fraction(t["ratio"]) for t in all_triples)
    min_ratio = min(Fraction(t["ratio"]) for t in all_triples)

    # Also check best same-ray merge (Weaker Reduction 1)
    best_merge_ratio = None
    best_merge_info = None
    m_cache = {}
    for m, rm in enumerate(rays):
        if len(rm) < 2:
            continue
        for ia in range(len(rm)):
            for ib in range(ia + 1, len(rm)):
                i, j = rm[ia], rm[ib]
                mkey = (m, min(steps[i], steps[j]), max(steps[i], steps[j]))
                if mkey not in m_cache:
                    s2 = same_ray_merge(steps, i, j)
                    c2 = exact_count_c(s2)
                    T2 = Fraction(c2, math.factorial(len(s2) - 2))
                    d2, _ = independent_closed_depth(s2)
                    m_cache[mkey] = (c2, T2, T2 / T0, d2)
                c2, T2, rat, d2 = m_cache[mkey]
                if best_merge_ratio is None or rat > best_merge_ratio:
                    best_merge_ratio = rat
                    best_merge_info = {
                        "ray_index": m, "i": i, "j": j,
                        "C_after": c2, "T_after": str(T2),
                        "ratio": str(rat), "depth_after": d2,
                    }

    # Summarize unique equivalence classes of eligible triples
    grouped = {}
    for t in all_triples:
        gkey = (t["ray_index"], tuple(t["s_k"]), tuple(t["s_i"]), tuple(t["s_j"]))
        if gkey not in grouped:
            grouped[gkey] = {
                "ray_index": t["ray_index"],
                "example_triple": (t["k"], t["i"], t["j"]),
                "s_k": t["s_k"], "s_i": t["s_i"], "s_j": t["s_j"],
                "alpha": t["alpha"], "beta": t["beta"],
                "C_after": t["C_after"], "T_after": t["T_after"],
                "ratio": t["ratio"], "ratio_float": t["ratio_float"],
                "depth_after": t["depth_after"],
                "label_triple_count": 0,
            }
        grouped[gkey]["label_triple_count"] += 1

    print(f"=== {name} ===")
    print(f"  n={n}, K={K}, ray_pops={[len(r) for r in rays]}, closed_depth={d}")
    print(f"  verification={verify_mode}")
    print(f"  C(s)={c0_c}, T(s)={T0} ({float(T0):.6f})")
    print(f"  eligible_rays={eligible_rays}, total_eligible_label_triples={len(all_triples)}")
    print(f"  min_ratio={min_ratio} ({float(min_ratio):.6f}), MAX_RATIO={max_ratio} ({float(max_ratio):.6f})")
    if best_merge_info:
        print(f"  best_same_ray_merge: ray={best_merge_info['ray_index']} ({best_merge_info['i']},{best_merge_info['j']}), "
              f"T'={best_merge_info['T_after']}, ratio={best_merge_info['ratio']} ({float(Fraction(best_merge_info['ratio'])):.6f}), d'={best_merge_info['depth_after']}")
    for g in sorted(grouped.values(), key=lambda x: (-x["ratio_float"], x["ray_index"])):
        print(f"    ray {g['ray_index']} (ex {g['example_triple']}, x{g['label_triple_count']} triples, "
              f"alpha={g['alpha']}, beta={g['beta']}): C'={g['C_after']}, T'={g['T_after']}, "
              f"ratio={g['ratio']} ({g['ratio_float']:.6f}), d'={g['depth_after']}")

    return {
        "name": name,
        "n": n,
        "K": K,
        "closed_depth": d,
        "depth_witness_normal": [witness[0], witness[1]],
        "depth_witness_positive_indices": witness[2],
        "steps": [list(v) for v in steps],
        "rays_ccw": rays,
        "ray_populations": [len(r) for r in rays],
        "eligible_rays": eligible_rays,
        "C_before": c0_c,
        "T_before": str(T0),
        "T_before_float": float(T0),
        "verification_mode": verify_mode,
        "total_eligible_label_triples": len(all_triples),
        "max_ratio": str(max_ratio),
        "max_ratio_float": float(max_ratio),
        "min_ratio": str(min_ratio),
        "best_same_ray_merge": best_merge_info,
        "grouped_eligible_choices": sorted(grouped.values(), key=lambda x: (-x["ratio_float"], x["ray_index"])),
        "all_eligible_label_triples": all_triples,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", type=Path, help="Optional output for all enumerated triples")
    args = parser.parse_args()
    fixtures = [
        ("G14_prescribed_ray_ref", [(-158, 1), (-182, -109), (-28, 60), (157, -99), (-131, -209), (342, 356)], True),
        ("W1_4ray_n9_d2", build_kray_fan([1, 20], [1, 1], [((1, 2), [1, 1, 1]), ((2, 1), [1, 1])]), True),
        ("W2_7ray_n9_d2_singleton_eligible", build_kray_fan([1, 20], [1, 1], [((1, 5), [1]), ((2, 4), [1]), ((3, 3), [1]), ((4, 2), [1]), ((5, 1), [1])]), True),
        ("W3_4ray_n12_d3", build_kray_fan([1, 1, 100], [1, 1, 100], [((3, 4), [1, 1, 1]), ((4, 3), [1, 1, 1])]), True),
        ("W4_4ray_n13_d3", build_kray_fan([1, 1, 50], [1, 1, 50], [((1, 2), [1, 1, 1, 1]), ((2, 1), [1, 1, 1])]), False),
        ("W5_5ray_n13_d3", build_kray_fan([1, 1, 50], [1, 1, 50], [((1, 3), [1, 1, 1]), ((1, 1), [1, 1]), ((3, 1), [1, 1])]), False),
    ]

    expected = [
        (2, 44, 6, Fraction(12, 11), None),
        (2, 8160, 24, Fraction(84, 85), Fraction(21, 17)),
        (2, 8160, 7, Fraction(84, 85), Fraction(21, 17)),
        (3, 3930048, 54, Fraction(20350, 20469), Fraction(8900, 6823)),
        (3, 44317440, 72, Fraction(37939, 38470), Fraction(9999, 7694)),
        (3, 44328960, 42, Fraction(15191, 15392), Fraction(9999, 7696)),
    ]
    results = []
    for (name, steps, full_py), (depth, count, triples, max_ratio, merge_ratio) in zip(fixtures, expected):
        res = verify_fixture(name, steps, full_pure_python=full_py)
        assert res["closed_depth"] == depth
        assert res["C_before"] == count
        assert res["total_eligible_label_triples"] == triples
        assert Fraction(res["max_ratio"]) == max_ratio
        if merge_ratio is not None:
            assert Fraction(res["best_same_ray_merge"]["ratio"]) == merge_ratio
        results.append(res)
        if name.startswith("W"):
            assert Fraction(res["max_ratio"]) < 1, f"Expected counterexample on {name}"
        elif name.startswith("G14"):
            assert Fraction(res["min_ratio"]) == Fraction(8, 11)
            assert Fraction(res["max_ratio"]) == Fraction(12, 11)

    if args.json:
        with args.json.open("w") as stream:
            json.dump(results, stream, indent=2)
            stream.write("\n")
    print("\nAll exact counterexample checks passed.")


if __name__ == "__main__":
    main()
