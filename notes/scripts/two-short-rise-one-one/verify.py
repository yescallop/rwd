#!/usr/bin/env python3
"""
Exact-arithmetic verification script for:
  "Exact 2/(n-1) Bound for Three Descents, Two Short Rises, and Opposite Tall-Rise Tails (1,1)"

Uses only Python standard library exact integer and Fraction arithmetic (no floats for geometry).
Checks:
  1. All algebraic constants, multiplicity identities, and uniform threshold inequalities
     (M_2 = 261,800,000,000,011,690).
  2. Full placement-partition and pairing checks on five n=10 (m=7: 5 tall + 2 short) fixtures:
       - Position A (023-like with two short rises)
       - Position A with height equalities (z1_y = delta_max, z2_y = delta_U)
       - Position B (sigma(L) < sigma(U) < 0) with sigma(E_+) > 0
       - Position B (sigma(L) < sigma(U) < 0) with sigma(E_+) < 0
       - Centered secondaries (w = L_x + U_x = 0)
     Tests both d(z1, z2) = 1 (adjacent short rises) and d(z1, z2) >= 2 rising cycles:
       - exact partition size |C| + |G_2| + |A_2| + |E_2| = m(m+1)
       - universal bound S <= 18
       - G_2 bound S <= 2
       - A_2 pointwise bound S <= 3 and coupled pair bound S(t, z_r) + S(z_r, t) <= 4
       - exact E_2 counts (<= 16 when d >= 2; exactly 6m - 20 when d = 1)
  3. Direct checks of Coupled Together-Order Exclusion with two short rises on n=17 (m=14)
     fixtures in both Position A (via E_-) and Position B (via (E_-, R*)).
"""

from fractions import Fraction
from itertools import permutations


def orient(ax, ay, bx, by, cx, cy):
    return (bx - ax) * (cy - ay) - (by - ay) * (cx - ax)


def segs_intersect(p1, p2, p3, p4):
    x1, y1 = p1
    x2, y2 = p2
    x3, y3 = p3
    x4, y4 = p4
    if max(x1, x2) < min(x3, x4) or max(x3, x4) < min(x1, x2):
        return False
    if max(y1, y2) < min(y3, y4) or max(y3, y4) < min(y1, y2):
        return False
    o1 = orient(x1, y1, x2, y2, x3, y3)
    o2 = orient(x1, y1, x2, y2, x4, y4)
    o3 = orient(x3, y3, x4, y4, x1, y1)
    o4 = orient(x3, y3, x4, y4, x2, y2)
    if o1 * o2 < 0 and o3 * o4 < 0:
        return True
    if o1 == 0 and min(x1, x2) <= x3 <= max(x1, x2) and min(y1, y2) <= y3 <= max(y1, y2):
        return True
    if o2 == 0 and min(x1, x2) <= x4 <= max(x1, x2) and min(y1, y2) <= y4 <= max(y1, y2):
        return True
    if o3 == 0 and min(x3, x4) <= x1 <= max(x3, x4) and min(y3, y4) <= y1 <= max(y3, y4):
        return True
    if o4 == 0 and min(x3, x4) <= x2 <= max(x3, x4) and min(y3, y4) <= y2 <= max(y3, y4):
        return True
    return False


def is_simple_closed(steps):
    n = len(steps)
    for i in range(n):
        dx1, dy1 = steps[i]
        dx2, dy2 = steps[(i + 1) % n]
        if dx1 * dy2 == dy1 * dx2 and (dx1 * dx2 + dy1 * dy2) < 0:
            return False
    pts = [(0, 0)]
    x, y = 0, 0
    for dx, dy in steps[:-1]:
        x += dx
        y += dy
        pts.append((x, y))
    for i in range(n):
        p1 = pts[i]
        p2 = pts[(i + 1) % n]
        for j in range(i + 2, n):
            if i == 0 and j == n - 1:
                continue
            if segs_intersect(p1, p2, pts[j], pts[(j + 1) % n]):
                return False
    return True


def count_u_cuts(residual, u):
    k = len(residual)
    cnt = 0
    for slot in range(k):
        if is_simple_closed([u] + residual[slot:] + residual[:slot]):
            cnt += 1
    return cnt


def cyc_dist(a, b, m):
    return min((a - b) % m, (b - a) % m)


def check_constants():
    print("=== 1. Exact Arithmetic Check of Two-Short-Rise Constants ===")
    M_ch = 1 + 2 * 8
    assert M_ch == 17
    G = 5 * 10**13

    # Small-ball threshold: 616^4 * 17^2 < G + 1
    lhs = (616**4) * (M_ch**2)
    assert lhs == 41_612_201_365_504
    assert lhs < G + 1

    # Exact multiplicity identity when d(z1, z2) = 1:
    # 4m + (6m - 20) + (m - 4)(m - 5) = m(m + 1)
    for m_test in [7, 10, 20, 100]:
        assert 4 * m_test + (6 * m_test - 20) + (m_test - 4) * (m_test - 5) == m_test * (m_test + 1)

    # Good-placement saving: 2(m-7)(m-4)/(m-1) = 2m - 20 + 36/(m-1) > 2m - 20
    for m_test in [8, 10, 100, 10**6]:
        assert Fraction(2 * (m_test - 7) * (m_test - 4), m_test - 1) == 2 * m_test - 20 + Fraction(36, m_test - 1)

    # Non-close non-good surplus:
    # A_2: < 16 (since 4 * (2/(m-1)) * 2(m-4) = 16(m-4)/(m-1) < 16)
    # E_2: Case I (d >= 2): <= 16 * 16 = 256; Case II (d = 1): (2/(m-1)) * 16*(6m-20) < 192
    assert 16 * 16 == 256
    assert 2 * 16 * 6 == 192
    assert 16 + 256 + 192 + 20 == 484

    # Near-extremal close surplus: 14*64 + 22*(14 + 34 + 7*(K_- + K_+)) = 1952 + 154*(K_- + K_+)
    assert 14 * 64 == 896
    assert 22 * (14 + 34) == 1056
    assert 896 + 1056 == 1952

    # Case 1 (g >= G): 1952 + m + 484 - 2m = 2436 - m <= 0
    M_case1 = 2436
    assert 1952 + 484 == M_case1

    # Case 2 (g < G, some unmarked |v_j| >= w/4):
    # 5236*(2G + 4) + 2436 - 2m <= 0  for m >= 2618*(2G + 4) + 1218
    assert 154 * 34 == 5236
    M_2 = 2618 * (2 * G + 4) + 1218
    assert 2 * M_2 == 5236 * (2 * G + 4) + 2436
    assert M_2 == 261_800_000_000_011_690
    assert M_2 < 262 * 10**15

    # Case 3 Position A:
    # Rare wrong-sense indices: 4*11 + 4*19 = 120
    # Non-ordinary close surplus: 14*64 + 22*(7*(2G+2) + 4 + 120) = 154*(2G+2) + 3624
    # Total expected surplus: < 154*(2G+2) + 3624 + 484 - m = 154*(2G+2) + 4108 - m
    assert 4 * 11 + 4 * 19 == 120
    assert 896 + 22 * (4 + 120) == 3624
    assert 3624 + 484 == 4108
    M_case3A = 154 * (2 * G + 2) + 4108
    assert M_case3A < M_2

    # Case 3 Position B:
    # Atypical cycles: 6*(22m + 588) / ((m-1)(m-2)) <= 1 for all m >= 159
    assert 14 * 64 - 14 * 22 == 588
    for m_test in [159, 160, 500, M_2]:
        assert 6 * (22 * m_test + 588) <= (m_test - 1) * (m_test - 2)
    assert 896 + 22 * (5 + 120) == 3646
    assert 1 + 3646 + 484 == 4131
    M_case3B = 77 * (2 * G + 2) + 2066
    assert 2 * M_case3B >= 154 * (2 * G + 2) + 4131
    assert M_case3B < M_2

    print(f"  G        = {G:,}")
    print(f"  M_case1  = {M_case1:,}")
    print(f"  M_case3A = {M_case3A:,}")
    print(f"  M_case3B = {M_case3B:,}")
    print(f"  M_2      = {M_2:,}  (uniform threshold for m = n - 3)")
    print("  PASS: All two-short-rise constant inequalities verified.\n")


def check_fixture_cycles(name, tall_rises, z1, z2, L, U, u, label):
    all_steps = tall_rises + [z1, z2, L, U, u]
    assert sum(v[0] for v in all_steps) == 0
    assert sum(v[1] for v in all_steps) == 0
    dL, dU = -L[1], -U[1]
    dmax = max(dL, dU)
    assert dL > 0 and dU > 0 and u[1] < 0
    assert 0 < z1[1] <= dmax and 0 < z2[1] <= dmax
    assert all(r[1] > dmax for r in tall_rises)
    sL = Fraction(L[0], L[1])
    sU = Fraction(U[0], U[1])
    assert sL < sU
    lows = [r for r in tall_rises if Fraction(r[0], r[1]) < sL]
    highs = [r for r in tall_rises if Fraction(r[0], r[1]) > sU]
    assert len(lows) == 1 and len(highs) == 1
    E_m, E_p = lows[0], highs[0]

    rises = tall_rises + [z1, z2]
    m = len(rises)
    max_S_all = 0
    max_S_G2 = 0
    max_S_A2 = 0
    max_pair_A2 = 0
    total_pairs_checked = 0
    adj_cycles_checked = 0
    sep_cycles_checked = 0

    for order in permutations(rises[1:]):
        pi = [rises[0], *order]
        i1 = pi.index(z1)
        i2 = pi.index(z2)
        d12 = cyc_dist(i1, i2, m)
        Z1 = {(i1 - 1) % m, i1}
        Z2 = {(i2 - 1) % m, i2}
        Z = Z1 | Z2

        if d12 == 1:
            adj_cycles_checked += 1
        else:
            sep_cycles_checked += 1

        cnt_C = 0
        cnt_G2 = 0
        cnt_A2 = 0
        cnt_E2 = 0

        # Evaluate all m(m+1) placements on pi
        # Together placements (part of C):
        for gi in range(m):
            for pair in ([L, U], [U, L]):
                res = pi[:gi + 1] + pair + pi[gi + 1:]
                S = count_u_cuts(res, u)
                max_S_all = max(max_S_all, S)
                assert S <= 18
                cnt_C += 1

        # Distinct-gap placements:
        S_grid = {}
        for gi in range(m):
            for gj in range(m):
                if gi == gj:
                    continue
                res = []
                for idx in range(m):
                    res.append(pi[idx])
                    if idx == gi:
                        res.append(L)
                    if idx == gj:
                        res.append(U)
                S = count_u_cuts(res, u)
                S_grid[(gi, gj)] = S
                max_S_all = max(max_S_all, S)
                assert S <= 18
                if cyc_dist(gi, gj, m) == 1:
                    cnt_C += 1
                elif gi not in Z and gj not in Z:
                    cnt_G2 += 1
                    max_S_G2 = max(max_S_G2, S)
                    assert S <= 2, f"G2 violation on {name}: S={S}"
                elif d12 >= 2 and (
                    (gi in Z1 and gj not in (Z | {(i1 - 2) % m, (i1 + 1) % m})) or
                    (gi in Z2 and gj not in (Z | {(i2 - 2) % m, (i2 + 1) % m})) or
                    (gj in Z1 and gi not in (Z | {(i1 - 2) % m, (i1 + 1) % m})) or
                    (gj in Z2 and gi not in (Z | {(i2 - 2) % m, (i2 + 1) % m}))
                ):
                    cnt_A2 += 1
                    max_S_A2 = max(max_S_A2, S)
                    assert S <= 3, f"A2 violation on {name}: S={S}"
                else:
                    cnt_E2 += 1

        assert cnt_C == 4 * m
        assert cnt_C + cnt_G2 + cnt_A2 + cnt_E2 == m * (m + 1)
        if d12 == 1:
            assert cnt_A2 == 0
            assert cnt_E2 == 6 * m - 20
        else:
            assert cnt_E2 <= 16

        # Check coupled pair bound Theorem 2 on all eligible pairs in A_2(pi)
        if d12 >= 2:
            for r_idx in (i1, i2):
                flanks = (pi[(r_idx - 1) % m], pi[(r_idx + 1) % m])
                for t_is_L, t_step in [(True, L), (False, U)]:
                    exc_rise = E_m if t_step[0] > 0 else E_p
                    if exc_rise in flanks:
                        continue
                    for j_other in range(m):
                        if j_other in (Z | {(r_idx - 2) % m, (r_idx + 1) % m}):
                            continue
                        g_before = (r_idx - 1) % m
                        g_after = r_idx
                        if t_is_L:
                            s1 = S_grid[(g_before, j_other)]
                            s2 = S_grid[(g_after, j_other)]
                        else:
                            s1 = S_grid[(j_other, g_before)]
                            s2 = S_grid[(j_other, g_after)]
                        total_pairs_checked += 1
                        max_pair_A2 = max(max_pair_A2, s1 + s2)
                        assert s1 + s2 <= 4, f"Pair violation on {name}: {s1}+{s2}"

    print(f"  [{name}] (n={m+3}, m={m}, {label}): {adj_cycles_checked} adj + {sep_cycles_checked} sep cycles, "
          f"max S={max_S_all}, max G2={max_S_G2}, max A2={max_S_A2}, "
          f"{total_pairs_checked} eligible pairs (max sum={max_pair_A2} <= 4)")


def check_n10_fixtures():
    print("=== 2. Full Placement-Partition & Pairing Checks on n=10 (m=7) Fixtures ===")
    # 1. Position A (023-like with two short rises)
    L = (40, -20); U = (-20, -20); z1 = (5, 10); z2 = (-12, 15)
    tall = [(-80, 30), (60, 30), (-3, 30), (-2, 30), (1, 30)]
    tall[1] = (tall[1][0] - (L[0] + U[0] + z1[0] + z2[0] + sum(r[0] for r in tall)), tall[1][1])
    u = (0, -(sum(r[1] for r in tall) + z1[1] + z2[1] + L[1] + U[1]))
    check_fixture_cycles("PosA_023_like", tall, z1, z2, L, U, u, "Pos A")

    # 2. Position A with height equalities z1_y == delta_max, z2_y == delta_U
    L = (40, -20); U = (-20, -15); z1 = (-30, 20); z2 = (18, 15)
    tall = [(-90, 25), (80, 25), (-5, 25), (3, 25), (2, 25)]
    tall[1] = (tall[1][0] - (L[0] + U[0] + z1[0] + z2[0] + sum(r[0] for r in tall)), tall[1][1])
    u = (0, -(sum(r[1] for r in tall) + z1[1] + z2[1] + L[1] + U[1]))
    check_fixture_cycles("PosA_height_eq", tall, z1, z2, L, U, u, "Pos A, z1_y=dmax, z2_y=dU")

    # 3. Position B with sigma(E_+) > 0
    L = (90, -10); U = (10, -10); z1 = (30, 5); z2 = (-8, 10)
    tall = [(-150, 12), (80, 12), (-20, 12), (-25, 12), (-15, 12)]
    tall[1] = (tall[1][0] - (L[0] + U[0] + z1[0] + z2[0] + sum(r[0] for r in tall)), tall[1][1])
    u = (0, -(sum(r[1] for r in tall) + z1[1] + z2[1] + L[1] + U[1]))
    check_fixture_cycles("PosB_Eplus_pos", tall, z1, z2, L, U, u, "Pos B, s(E+)>0")

    # 4. Position B with sigma(E_+) < 0
    L = (100, -10); U = (20, -10); z1 = (120, 8); z2 = (40, 6)
    tall = [(-180, 12), (-10, 12), (-30, 12), (-35, 12), (-35, 12)]
    tall[0] = (tall[0][0] - (L[0] + U[0] + z1[0] + z2[0] + sum(r[0] for r in tall)), tall[0][1])
    u = (0, -(sum(r[1] for r in tall) + z1[1] + z2[1] + L[1] + U[1]))
    check_fixture_cycles("PosB_Eplus_neg", tall, z1, z2, L, U, u, "Pos B, s(E+)<0")

    # 5. Centered secondaries (w = 0)
    L = (40, -20); U = (-40, -20); z1 = (15, 12); z2 = (-10, 20)
    tall = [(-90, 25), (75, 25), (-5, 25), (3, 25), (2, 25)]
    tall[1] = (tall[1][0] - (L[0] + U[0] + z1[0] + z2[0] + sum(r[0] for r in tall)), tall[1][1])
    u = (0, -(sum(r[1] for r in tall) + z1[1] + z2[1] + L[1] + U[1]))
    check_fixture_cycles("Centered_w0", tall, z1, z2, L, U, u, "Centered w=0")
    print("  PASS: All 5 two-short-rise n=10 fixtures verified.\n")


def check_coupled_together_exclusion_two_short():
    print("=== 3. Coupled Together-Order Exclusion with Two Short Rises (n=17, m=14) ===")
    # Position A (023-like, m=14: 12 tall rises + 2 short rises)
    L = (400, -200); U = (-200, -200); z1 = (30, 100); z2 = (-25, 150)
    E_m = (-800, 300)
    bulks = [(-10 - 2 * k, 300) for k in range(10)]
    sx = L[0] + U[0] + z1[0] + z2[0] + E_m[0] + sum(r[0] for r in bulks)
    E_p = (-sx, 300)
    pi = [E_m] + bulks + [E_p, z1, z2]
    u = (0, -(sum(r[1] for r in pi) + L[1] + U[1]))
    assert sum(r[0] for r in pi) + L[0] + U[0] + u[0] == 0
    for i in [5, 6]:
        sUL = count_u_cuts(pi[:i + 1] + [U, L] + pi[i + 1:], u)
        sLU = count_u_cuts(pi[:i + 1] + [L, U] + pi[i + 1:], u)
        assert sUL + sLU <= 4, f"PosA violation at i={i}: {sUL}+{sLU}"
    print("  Pos A (023-like, m=14): ordinary negative-bulk gaps i=5,6 satisfy |UL|+|LU| <= 4.")

    # Position B: -(E_-)_x = 9500 < w = 10000 < -(E_-)_x - R*_x = 10600
    L = (9000, -100); U = (1000, -100); z1 = (5000, 50); z2 = (3000, 100)
    E_m = (-9500, 101)
    bulks = [(-1100 - 10 * k, 105) for k in range(10)]
    sx = L[0] + U[0] + z1[0] + z2[0] + E_m[0] + sum(r[0] for r in bulks)
    E_p = (-sx, 105)
    assert Fraction(E_p[0], E_p[1]) > Fraction(U[0], U[1])
    assert -E_m[0] < L[0] + U[0] < -E_m[0] - bulks[0][0]
    pi = [E_m] + bulks + [E_p, z1, z2]
    u = (0, -(sum(r[1] for r in pi) + L[1] + U[1]))
    assert sum(r[0] for r in pi) + L[0] + U[0] + u[0] == 0
    for i in [5, 6]:
        sUL = count_u_cuts(pi[:i + 1] + [U, L] + pi[i + 1:], u)
        sLU = count_u_cuts(pi[:i + 1] + [L, U] + pi[i + 1:], u)
        assert sUL + sLU <= 4, f"PosB violation at i={i}: {sUL}+{sLU}"
    print("  Pos B (-(E_-)_x < w < -(E_-)_x - R*_x, m=14): ordinary gaps i=5,6 satisfy |UL|+|LU| <= 4.")
    print("  PASS: Coupled together-order exclusion verified in Positions A and B.\n")


if __name__ == "__main__":
    check_constants()
    check_n10_fixtures()
    check_coupled_together_exclusion_two_short()
    print("ALL TWO-SHORT-RISE VERIFICATION CHECKS PASSED!")
