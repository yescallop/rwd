#!/usr/bin/env python3
"""
Reproducible exact-arithmetic verification script for the opposite-tail (1,1)
exact depth-3 proof (base commit d41ef4ac7735111011d24697b986a51749bb36bb).

Uses only Python 3 standard library and exact integer arithmetic for all
geometric orientation and intersection checks (no floating-point geometry).
"""

import itertools
import json
import os
import random
from fractions import Fraction


def cross(a, b):
    return a[0] * b[1] - a[1] * b[0]


def seg_intersect_closed(p1, p2, q1, q2):
    if max(p1[0], p2[0]) < min(q1[0], q2[0]) or max(q1[0], q2[0]) < min(p1[0], p2[0]):
        return False
    if max(p1[1], p2[1]) < min(q1[1], q2[1]) or max(q1[1], q2[1]) < min(p1[1], p2[1]):
        return False
    d1 = cross((p2[0] - p1[0], p2[1] - p1[1]), (q1[0] - p1[0], q1[1] - p1[1]))
    d2 = cross((p2[0] - p1[0], p2[1] - p1[1]), (q2[0] - p1[0], q2[1] - p1[1]))
    d3 = cross((q2[0] - q1[0], q2[1] - q1[1]), (p1[0] - q1[0], p1[1] - q1[1]))
    d4 = cross((q2[0] - q1[0], q2[1] - q1[1]), (p2[0] - q1[0], p2[1] - q1[1]))
    if d1 == 0 and d2 == 0 and d3 == 0 and d4 == 0:
        return True
    return (d1 * d2 <= 0) and (d3 * d4 <= 0)


def is_simple_cycle(steps):
    """Exact integer simplicity test. Returns (is_simple, orientation_sign)."""
    n = len(steps)
    pts = [(0, 0)]
    for dx, dy in steps[:-1]:
        pts.append((pts[-1][0] + dx, pts[-1][1] + dy))
    # Reject adjacent opposite collinear backtracking
    for i in range(n):
        a = steps[i]
        b = steps[(i + 1) % n]
        if cross(a, b) == 0 and (a[0] * b[0] + a[1] * b[1] < 0):
            return False, 0
    # Reject any nonadjacent closed-segment intersection
    for i in range(n):
        p1, p2 = pts[i], pts[(i + 1) % n]
        for j in range(i + 2, n):
            if i == 0 and j == n - 1:
                continue
            q1, q2 = pts[j], pts[(j + 1) % n]
            if seg_intersect_closed(p1, p2, q1, q2):
                return False, 0
    area2 = 0
    for i in range(n):
        x1, y1 = pts[i]
        x2, y2 = pts[(i + 1) % n]
        area2 += x1 * y2 - x2 * y1
    return True, (1 if area2 > 0 else -1)


def count_reinsertions(res_steps, u):
    L = len(res_steps)
    hits = []
    for slot in range(L):
        full = [u] + res_steps[slot:] + res_steps[:slot]
        ok, sgn = is_simple_cycle(full)
        if ok:
            hits.append((slot, sgn))
    return hits


def analyze_rising_cycle(rises, L, U, u):
    m = len(rises)
    total_S = 0
    together_S = []
    neigh_S = []
    sep_S = []

    def place_two(a, ga, b, gb):
        seq = []
        for k in range(m):
            seq.append(rises[k])
            if k == ga:
                seq.append(a)
            if k == gb:
                seq.append(b)
        return seq

    for i in range(m):
        res_UL = rises[: i + 1] + [U, L] + rises[i + 1 :]
        res_LU = rises[: i + 1] + [L, U] + rises[i + 1 :]
        h_UL = count_reinsertions(res_UL, u)
        h_LU = count_reinsertions(res_LU, u)
        together_S.append((i, len(h_UL), len(h_LU), h_UL, h_LU))
        total_S += len(h_UL) + len(h_LU)

        j = (i + 1) % m
        h_UnL = count_reinsertions(place_two(U, i, L, j), u)
        h_LnU = count_reinsertions(place_two(L, i, U, j), u)
        neigh_S.append((i, len(h_UnL), len(h_LnU), h_UnL, h_LnU))
        total_S += len(h_UnL) + len(h_LnU)

        for j2 in range(m):
            if j2 == i or j2 == (i + 1) % m or j2 == (i - 1) % m:
                continue
            h_sep = count_reinsertions(place_two(U, i, L, j2), u)
            sep_S.append((i, j2, len(h_sep)))
            total_S += len(h_sep)

    return total_S, together_S, neigh_S, sep_S


def verify_constants():
    """Verify the explicit constants used in the main proof."""
    gamma = Fraction(1, 8)
    M = 1 + int(2 / gamma)
    assert M == 17
    # Small-ball factor: sqrt(7*pi/6) < 2
    assert Fraction(7, 6) * Fraction(22, 7) < 4
    # Close-surplus coefficient in Case 1: 22 * 7 * 2 * (2 * sqrt(17)) = 616 * sqrt(17)
    G = 5 * 10**13
    assert 616**4 * M**2 < G + 1, "G too small for Case 1"
    # Subcase 2a threshold: 1056 + 154 * 34 * (2G + 2) + 8
    M_2a = 1056 + 154 * 34 * (2 * G + 2) + 8
    # Subcase 2b threshold: 154 * (2G + 2) + 2120
    M_2b = 154 * (2 * G + 2) + 2120
    # Case 1 threshold: 1064
    M0 = max(1064, M_2a, M_2b)
    assert M0 == 5236 * (2 * G + 2) + 1064
    assert M0 < 6 * 10**17
    print(f"[OK] Constants verified: gamma=1/8, M=17, G={G:,}, M0={M0:,}")


def check_normalized_lemmas(rises, L, U, u):
    """Verify all structural lemmas on a normalized (u=(0,-H), w>0) rising cycle."""
    m = len(rises)
    w = L[0] + U[0]
    assert u[0] == 0 and u[1] < 0 and L[0] > 0 and U[0] < 0 and w > 0
    assert sum(r[0] for r in rises) == -w
    assert sum(r[1] for r in rises) + L[1] + U[1] + u[1] == 0

    sig_L = Fraction(L[0], L[1])
    sig_U = Fraction(U[0], U[1])
    assert sig_L < 0 < sig_U

    lows = [i for i, r in enumerate(rises) if Fraction(r[0], r[1]) < sig_L]
    highs = [i for i, r in enumerate(rises) if Fraction(r[0], r[1]) > sig_U]
    assert len(lows) == 1 and len(highs) == 1
    idx_Em, idx_Ep = lows[0], highs[0]
    assert -rises[idx_Em][0] > L[0] > w

    marked = {idx_Em, idx_Ep}
    for i, r in enumerate(rises):
        if abs(r[0]) * 4 >= w:
            marked.add(i)

    tot, tog, nei, sep = analyze_rising_cycle(rises, L, U, u)

    # Universal bounds
    for i, c_ul, c_lu, _, _ in tog:
        assert c_ul <= 7 and c_lu <= 7
    for i, c_unl, c_lnu, _, _ in nei:
        assert c_unl <= 8 and c_lnu <= 8
    for _, _, c_sep in sep:
        assert c_sep <= 2

    # Coupled ordinary-gap bound
    for i, c_ul, c_lu, h_ul, h_lu in tog:
        nbhd = [(i + d) % m for d in range(-2, 5)]
        if any(k in marked for k in nbhd):
            continue
        assert c_ul <= 3 and c_lu <= 3
        has_right_UL = any(sgn == -1 for _, sgn in h_ul)
        has_left_LU = any(sgn == 1 for _, sgn in h_lu)
        if not has_right_UL and not has_left_LU:
            xi = rises[i][0]
            xip1 = rises[(i + 1) % m][0]
            assert c_ul + c_lu <= 4 + (1 if xi * xip1 < 0 else 0)

    return tot - 2 * m * (m + 1), tog, nei, sep


def main():
    verify_constants()

    base_dir = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(base_dir, "test_cases.json"), "r") as f:
        data = json.load(f)

    for case in data["cases"]:
        name = case["name"]
        L = tuple(case["L"])
        U = tuple(case["U"])
        u = tuple(case["u"])
        rises = [tuple(r) for r in case["rises"]]
        m = len(rises)
        if case["normalized"]:
            surp, tog, nei, sep = check_normalized_lemmas(rises, L, U, u)
        else:
            tot, tog, nei, sep = analyze_rising_cycle(rises, L, U, u)
            surp = tot - 2 * m * (m + 1)
            if name == "013_four_same_sense_cuts":
                # Confirm gap 0 has (|UL|, |LU|) = (0, 4) and |f(R_0)| >> |w|/4
                assert tog[0][1] == 0 and tog[0][2] == 4
                f = lambda v: (-u[1]) * v[0] + u[0] * v[1]
                w = f((L[0] + U[0], L[1] + U[1]))
                assert abs(f(rises[0])) * 4 > abs(w)
        print(
            f"[OK] {name} (m={m}): total_surplus={surp}, "
            f"tog_surp={sum(x[1]+x[2]-4 for x in tog)}, "
            f"nei_surp={sum(x[1]+x[2]-4 for x in nei)}, "
            f"sep_surp={sum(x[2]-2 for x in sep)}"
        )

    # Exhaustive check over all 5! = 120 rising cycles for 023 at m = 6
    L6, U6, u6 = (400, -2), (-200, -2), (0, -14)
    Em6, Ep6 = (-800, 3), (600, 3)
    others6 = [(-2, 3), (-1, 3), (1, 3), (2, 3), Ep6]
    tot_surp6 = 0
    max_surp6 = -10**9
    for perm in itertools.permutations(others6):
        surp, _, _, _ = check_normalized_lemmas([Em6] + list(perm), L6, U6, u6)
        tot_surp6 += surp
        if surp > max_surp6:
            max_surp6 = surp
    print(
        f"[OK] Exhaustive 023 (m=6, all 120 rising cycles): "
        f"avg_surplus={tot_surp6/120:.4f}, max_cycle_surplus={max_surp6}"
    )

    # Deterministic random adversarial stress test (30 instances)
    rng = random.Random(20261203)
    tested = 0
    for trial in range(60):
        m = rng.randint(10, 15)
        dL, dU = rng.randint(10, 40), rng.randint(10, 40)
        maxd = max(dL, dU)
        if trial % 3 == 0:
            Ux = -rng.randint(1, 5)
            Lx = rng.randint(5000, 15000)
        else:
            Ux = -rng.randint(500, 4000)
            Lx = -Ux + rng.randint(500, 4000)
        w = Lx + Ux
        y_Em, y_Ep = rng.randint(maxd + 1, maxd + 25), rng.randint(maxd + 1, maxd + 25)
        x_Em = (-Lx * y_Em) // dL - rng.randint(1, 1500)
        x_Ep = -((Ux * y_Ep) // dU) + rng.randint(1, 1500)
        rem = -w - x_Em - x_Ep
        bulk = []
        for j in range(m - 2):
            yj = rng.randint(maxd + 1, maxd + 25)
            if j < m - 3:
                xj = rem // (m - 2 - j) + rng.randint(-max(1, w // 25), max(1, w // 25))
            else:
                xj = rem
            lo = -(Lx * yj // dL) + 1
            hi = -Ux * yj // dU - 1
            if not (lo < xj < hi):
                bulk = None
                break
            bulk.append((xj, yj))
            rem -= xj
        if bulk is None:
            continue
        rises = [(x_Em, y_Em), (x_Ep, y_Ep)] + bulk
        rng.shuffle(rises)
        H = sum(y for _, y in rises) - dL - dU
        check_normalized_lemmas(rises, (Lx, -dL), (Ux, -dU), (0, -H))
        tested += 1
        if tested >= 25:
            break
    print(f"[OK] Adversarial stress tests passed ({tested} random instances, 0 violations).")


if __name__ == "__main__":
    main()
