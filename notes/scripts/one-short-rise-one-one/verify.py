#!/usr/bin/env python3
"""
Exact-arithmetic verification script for:
  "Exact 2/(n-1) Bound for Three Descents, One Short Rise, and Opposite Tall-Rise Tails (1,1)"

Uses only Python standard library exact integer and Fraction arithmetic (no floats for geometry).
Checks:
  1. All algebraic constants and uniform threshold inequalities (M_* = 261,800,000,000,008,585).
  2. Exhaustive n=9 (m=6, 5 tall rises + 1 short rise) checks of the Coupled Short-Rise Pair
     Theorem (S(t,z;g) + S(z,t;g) <= 4 away from E_-, E_+) across 5 regimes:
       - Position A (023-like drift obstruction with short rise)
       - Position A with height equality z_y = delta_max
       - Position B (sigma(L) < sigma(U) < 0) with sigma(E_+) > 0
       - Position B (sigma(L) < sigma(U) < 0) with sigma(E_+) < 0
       - Centered secondaries (w = L_x + U_x = 0)
  3. Direct checks of Coupled Together-Order Exclusion on n=15 (m=12) fixtures in both
     Position A (via E_-) and Position B (via the 2-edge subpath (E_-, R*)).
  4. Direct check of the Coupled Short-Rise Pair Theorem on a two-short-rise (1,1) fixture (n=10).
"""

from fractions import Fraction
from itertools import permutations
import random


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


def check_constants():
    print("=== 1. Exact Arithmetic Check of Proof Constants ===")
    gamma_inv = 8
    M_ch = 1 + 2 * gamma_inv
    assert M_ch == 17
    G = 5 * 10**13

    # 616 * sqrt(17) * (G + 1)^(-1/4) < 1  <=>  616^4 * 17^2 < G + 1
    lhs = (616**4) * (M_ch**2)
    assert lhs == 41_612_201_365_504
    assert lhs < G + 1

    # Good-placement saving: 2(m-5)(m-3)/(m-1) = 2m - 14 + 16/(m-1) > 2m - 14
    for m_test in [6, 7, 10, 100, 10**6]:
        assert Fraction(2 * (m_test - 5) * (m_test - 3), m_test - 1) == 2 * m_test - 14 + Fraction(16, m_test - 1)

    # Case 1 (g >= G): 1392 + m + 48 + 8 - (2m - 14) = 1462 - m <= 0
    M_case1 = 1462
    assert 154 * 2 + 1084 == 1392
    assert 1392 + 48 + 8 + 14 == M_case1

    # Case 2 (g < G, some unmarked |v_j| >= w/4):
    # 5236*(2G+3) + 1462 - 2m <= 0  for m >= 2618*(2G+3) + 731
    assert 154 * 34 == 5236
    M_star = 2618 * (2 * G + 3) + 731
    assert 2 * M_star == 5236 * (2 * G + 3) + 1462
    assert M_star == 261_800_000_000_008_585
    assert M_star < 262 * 10**15

    # Case 3 Position A:
    # Non-ordinary close surplus <= 336 + 22*(7*(2G+2) + 2 + 104) = 154*(2G+2) + 2668
    # Total expected surplus < 154*(2G+2) + 2738 - m <= 0
    assert 7 * 48 == 336
    assert 336 + 22 * (2 + 104) == 2668
    assert 2668 + 48 + 8 + 14 == 2738
    M_case3A = 154 * (2 * G + 2) + 2738
    assert M_case3A < M_star

    # Case 3 Position B:
    # Atypical cycle contribution: 2*(22m + 182)/((m-1)(m-2)) <= 1 for all m >= 54
    for m_test in [54, 55, 100, M_star]:
        assert 2 * (22 * m_test + 182) <= (m_test - 1) * (m_test - 2)
    assert 336 + 22 * (3 + 104) == 2690
    assert 1 + 2690 + 48 + 8 + 14 == 2761
    M_case3B = 77 * (2 * G + 2) + 1381
    assert 2 * M_case3B >= 154 * (2 * G + 2) + 2761
    assert M_case3B < M_star

    print(f"  G        = {G:,}")
    print(f"  M_case1  = {M_case1:,}")
    print(f"  M_case3A = {M_case3A:,}")
    print(f"  M_case3B = {M_case3B:,}")
    print(f"  M_*      = {M_star:,}  (uniform threshold for m = n - 3)")
    print("  PASS: All exact constant inequalities verified.\n")


def verify_fixture_exhaustive(name, tall_rises, z, L, U, u, label):
    all_steps = tall_rises + [z, L, U, u]
    assert sum(v[0] for v in all_steps) == 0
    assert sum(v[1] for v in all_steps) == 0
    dL, dU = -L[1], -U[1]
    dmax = max(dL, dU)
    assert dL > 0 and dU > 0 and u[1] < 0
    assert 0 < z[1] <= dmax
    assert all(r[1] > dmax for r in tall_rises)
    sL = Fraction(L[0], L[1])
    sU = Fraction(U[0], U[1])
    assert sL < sU
    lows = [r for r in tall_rises if Fraction(r[0], r[1]) < sL]
    highs = [r for r in tall_rises if Fraction(r[0], r[1]) > sU]
    assert len(lows) == 1 and len(highs) == 1
    E_minus, E_plus = lows[0], highs[0]

    mt = len(tall_rises)
    m = mt + 1
    n = m + 3
    pair_violations = 0
    max_pair_sum = 0
    total_A_surplus = 0
    total_A_count = 0
    n_tau = 0

    for perm in permutations(tall_rises[1:]):
        n_tau += 1
        tau = [tall_rises[0]] + list(perm)
        for t1, t2 in [(L, U), (U, L)]:
            for j in range(mt):
                for g in range(mt):
                    if min((g - j) % mt, (j - g) % mt) < 2:
                        continue
                    R_m1 = tau[g]
                    R_1 = tau[(g + 1) % mt]
                    s_pair = []
                    for pair in ([t1, z], [z, t1]):
                        res = []
                        for idx in range(mt):
                            res.append(tau[idx])
                            if idx == g:
                                res.extend(pair)
                            if idx == j:
                                res.append(t2)
                        s_pair.append(count_u_cuts(res, u))
                    assert max(s_pair) <= 3
                    s_sum = s_pair[0] + s_pair[1]
                    total_A_surplus += s_sum - 4
                    total_A_count += 2
                    exceptional_rise = E_minus if t1[0] > 0 else E_plus
                    if exceptional_rise not in (R_m1, R_1):
                        max_pair_sum = max(max_pair_sum, s_sum)
                        if s_sum > 4:
                            pair_violations += 1

    avg_A = Fraction(total_A_surplus, mt * n_tau)
    print(f"  [{name}] (n={n}, m={m}, {label}): {total_A_count} A-placements, "
          f"max S(t,z)+S(z,t) on eligible gaps = {max_pair_sum}, avg A-surplus/pi = {float(avg_A):.4f}")
    assert pair_violations == 0
    assert avg_A < 8


def check_n9_fixtures():
    print("=== 2. Exhaustive n=9 (m=6) Coupled Short-Rise Pair Checks ===")
    # 1. Position A (023-like)
    L = (40, -20); U = (-20, -20); z = (5, 10)
    tall = [(-80, 30), (60, 30), (-3, 30), (-2, 30), (0, 30)]
    tall[1] = (tall[1][0] - (L[0] + U[0] + z[0] + sum(r[0] for r in tall)), tall[1][1])
    u = (0, -(sum(r[1] for r in tall) + z[1] + L[1] + U[1]))
    verify_fixture_exhaustive("PosA_023_like", tall, z, L, U, u, "Pos A")

    # 2. Position A with height equality z_y == delta_max
    L = (40, -20); U = (-20, -15); z = (-30, 20)
    tall = [(-90, 25), (80, 25), (-5, 25), (3, 25), (2, 25)]
    tall[1] = (tall[1][0] - (L[0] + U[0] + z[0] + sum(r[0] for r in tall)), tall[1][1])
    u = (0, -(sum(r[1] for r in tall) + z[1] + L[1] + U[1]))
    verify_fixture_exhaustive("PosA_height_eq", tall, z, L, U, u, "Pos A, z_y=dmax")

    # 3. Position B with sigma(E_+) > 0
    L = (90, -10); U = (10, -10); z = (30, 5)
    tall = [(-150, 12), (80, 12), (-20, 12), (-25, 12), (-15, 12)]
    tall[1] = (tall[1][0] - (L[0] + U[0] + z[0] + sum(r[0] for r in tall)), tall[1][1])
    u = (0, -(sum(r[1] for r in tall) + z[1] + L[1] + U[1]))
    verify_fixture_exhaustive("PosB_Eplus_pos", tall, z, L, U, u, "Pos B, s(E+)>0")

    # 4. Position B with sigma(E_+) < 0
    L = (100, -10); U = (20, -10); z = (120, 8)
    tall = [(-130, 12), (-10, 12), (-30, 12), (-35, 12), (-35, 12)]
    tall[0] = (tall[0][0] - (L[0] + U[0] + z[0] + sum(r[0] for r in tall)), tall[0][1])
    u = (0, -(sum(r[1] for r in tall) + z[1] + L[1] + U[1]))
    verify_fixture_exhaustive("PosB_Eplus_neg", tall, z, L, U, u, "Pos B, s(E+)<0")

    # 5. Centered secondaries (w = 0)
    L = (40, -20); U = (-40, -20); z = (15, 12)
    tall = [(-90, 25), (75, 25), (-5, 25), (3, 25), (2, 25)]
    tall[1] = (tall[1][0] - (L[0] + U[0] + z[0] + sum(r[0] for r in tall)), tall[1][1])
    u = (0, -(sum(r[1] for r in tall) + z[1] + L[1] + U[1]))
    verify_fixture_exhaustive("Centered_w0", tall, z, L, U, u, "Centered w=0")
    print("  PASS: All 5 exhaustive n=9 fixtures verified.\n")


def check_coupled_together_exclusion():
    print("=== 3. Coupled Together-Order Exclusion Checks (n=15, m=12) ===")
    # Position A (023-like with m=12: 11 tall rises + 1 short rise, all bulk |x| < w/4)
    # L = (400, -200), U = (-200, -200), w = 200, w/4 = 50.
    L = (400, -200); U = (-200, -200); z = (30, 100)
    E_m = (-800, 300)
    bulks = [(-10, 300), (-12, 300), (-14, 300), (-16, 300), (-18, 300),
             (-20, 300), (-22, 300), (-24, 300), (-26, 300)]
    sx = L[0] + U[0] + z[0] + E_m[0] + sum(r[0] for r in bulks)
    E_p = (-sx, 300)
    pi = [E_m] + bulks + [E_p, z]
    u = (0, -(sum(r[1] for r in pi) + L[1] + U[1]))
    assert sum(r[0] for r in pi) + L[0] + U[0] + u[0] == 0
    m = len(pi)
    # Check ordinary gap i = 4 (R_2..R_8 are all negative bulks, avoiding E_m(0), E_p(10), z(11))
    for i in [4, 5]:
        res_UL = pi[:i + 1] + [U, L] + pi[i + 1:]
        res_LU = pi[:i + 1] + [L, U] + pi[i + 1:]
        sUL = count_u_cuts(res_UL, u)
        sLU = count_u_cuts(res_LU, u)
        assert sUL + sLU <= 4, f"PosA violation at i={i}: {sUL}+{sLU}"
    print(f"  Pos A (023-like, m=12): ordinary negative-bulk gaps i=4,5 satisfy |UL|+|LU| <= 4.")

    # Position B: sL < sU < 0, -(E_-)_x < w, but -(E_-)_x - R*_x > w!
    # L = (9000, -100), U = (1000, -100), w = 10000, w/4 = 2500.
    # E_- = (-9500, 101) has -(E_-)_x = 9500 < w = 10000!
    # Every bulk R has s(R) < -10 and R_y = 105 => -R_x > 1050 > 1000 = U_x, and |R_x| < 2500 = w/4!
    L = (9000, -100); U = (1000, -100); z = (5000, 50)
    E_m = (-9500, 101)
    bulks = [(-1100 - 10 * k, 105) for k in range(9)]
    sx = L[0] + U[0] + z[0] + E_m[0] + sum(r[0] for r in bulks)
    E_p = (-sx, 105)
    assert Fraction(E_p[0], E_p[1]) > Fraction(U[0], U[1])
    assert -E_m[0] < L[0] + U[0] < -E_m[0] - bulks[0][0]
    pi = [E_m] + bulks + [E_p, z]
    u = (0, -(sum(r[1] for r in pi) + L[1] + U[1]))
    assert sum(r[0] for r in pi) + L[0] + U[0] + u[0] == 0
    for i in [4, 5]:
        res_UL = pi[:i + 1] + [U, L] + pi[i + 1:]
        res_LU = pi[:i + 1] + [L, U] + pi[i + 1:]
        sUL = count_u_cuts(res_UL, u)
        sLU = count_u_cuts(res_LU, u)
        assert sUL + sLU <= 4, f"PosB violation at i={i}: {sUL}+{sLU}"
    print(f"  Pos B (-(E_-)_x = 9500 < w = 10000 < -(E_-)_x - R*_x = 10600, m=12): "
          f"ordinary gaps i=4,5 satisfy |UL|+|LU| <= 4.")
    print("  PASS: Coupled together-order exclusion verified in Positions A and B.\n")


def check_two_short_rises():
    print("=== 4. Two-Short-Rise Coupled Pair Check (n=10, 5 tall + 2 short) ===")
    L = (40, -20); U = (-20, -20)
    z1 = (5, 10); z2 = (-12, 15)
    tall = [(-80, 30), (60, 30), (-3, 30), (-2, 30), (1, 30)]
    sx = L[0] + U[0] + z1[0] + z2[0] + sum(r[0] for r in tall)
    tall[1] = (tall[1][0] - sx, tall[1][1])
    u = (0, -(sum(r[1] for r in tall) + z1[1] + z2[1] + L[1] + U[1]))
    E_m, E_p = tall[0], tall[1]

    # Fix tau of 5 tall rises, insert z2 into a gap g2, then check isolated (t, z1) vs (z1, t)
    # in a gap g1 != g2 (so z1 is tall-flanked) with t' in a tall-tall gap j separated by >= 2 tall rises!
    tau = list(tall)
    mt = len(tau)
    checked = 0
    max_sum = 0
    for g2 in range(mt):
        for t1, t2 in [(L, U), (U, L)]:
            for j in range(mt):
                if j == g2:
                    continue
                for g1 in range(mt):
                    if g1 == g2 or min((g1 - j) % mt, (j - g1) % mt) < 2:
                        continue
                    R_m1 = tau[g1]
                    R_1 = tau[(g1 + 1) % mt]
                    if R_m1 in (E_m, E_p) or R_1 in (E_m, E_p):
                        continue
                    s_pair = []
                    for pair in ([t1, z1], [z1, t1]):
                        res = []
                        for idx in range(mt):
                            res.append(tau[idx])
                            if idx == g2:
                                res.append(z2)
                            if idx == g1:
                                res.extend(pair)
                            if idx == j:
                                res.append(t2)
                        s_pair.append(count_u_cuts(res, u))
                    checked += 1
                    max_sum = max(max_sum, sum(s_pair))
                    assert sum(s_pair) <= 4
    print(f"  Checked {checked} isolated two-short-rise pairs: max S(t,z1)+S(z1,t) = {max_sum} <= 4.")
    print("  PASS: Two-short-rise coupled pair bound verified.\n")


if __name__ == "__main__":
    check_constants()
    check_n9_fixtures()
    check_coupled_together_exclusion()
    check_two_short_rises()
    print("ALL VERIFICATION CHECKS PASSED!")
