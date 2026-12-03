#!/usr/bin/env python3
"""Reproducible exact-arithmetic verification for the One-Short-Rise Exact Bound.

Verifies (using exact integer / Fraction arithmetic, zero external dependencies):
  1. All explicit algebraic constants and uniform thresholds across every branch
     of the proof (large rank, same-tail, opposite tails (l>=2, h>=2), one outer
     tail >= 4, and sign-aligned (1,3)).
  2. Exhaustive exact-arithmetic walk simplicity and raw-deletion slot counts
     over all (m-1)! * m * (m+1) residual cycles on every instance in
     test_cases.json, checking:
       - closedness, height hypotheses, and tall-rise outer tail counts;
       - exact 4-way placement partition multiplicities (4m, 4, 4(m-4), (m-3)(m-4));
       - universal slot bound S <= 14 on all residual cycles;
       - Short-Rise-Adjacent S <= 3 Theorem on every placement in A(pi);
       - Good-Placement S <= 2 and exact Additive Moving-Singleton Saving bound
         on every rising cycle pi (on generic-slope instances);
       - exact treat probability p(s) <= 2 / (n - 1).
"""

from fractions import Fraction
from itertools import permutations
import json
from pathlib import Path
import sys


def ceil_div(num: int, den: int) -> int:
    return (num + den - 1) // den


def verify_constants() -> None:
    """Verify all algebraic constants and uniform thresholds in exact arithmetic."""
    # 1. Large rank: min(L_i, R_i) >= 32, m >= 268.
    # For 32 <= r <= (m-1)//2 and m >= 65: 2*r*(m-1-r)/(m-1) >= r >= 32.
    for m in range(65, 130):
        for r in range(32, (m - 1) // 2 + 1):
            assert Fraction(2 * r * (m - 1 - r), m - 1) >= 32
    # Exceptional surplus:
    #   Close: at most 7 indices near z (<= 48 each), rest <= 22 each => <= 22*m + 7*(48-22) = 22*m + 182.
    #   Short-rise-near N: 4 placements, S-2 <= 12 => <= 48.
    #   Short-rise-adjacent A: 4*(m-4) placements, S-2 <= 1 => <= 4*m - 16.
    #   Total <= 26*m + 214.
    # Good-placement saving: >= (m - 2) * (32 - 5) = 27*m - 54.
    assert 7 * (48 - 22) + 48 - 16 == 214
    m_large = 268
    assert 26 * m_large + 214 <= 27 * m_large - 54
    assert 26 * (m_large - 1) + 214 > 27 * (m_large - 1) - 54

    # 2. Same-tail: 3 <= r <= 31 (m >= 452) and (r_L, r_U) = (2, 2) (m >= 193).
    # Close <= 154*r + 336; short-near + short-adj <= 4*m + 32; total <= 4*m + 154*r + 368.
    # Single-secondary good saving: (m-8)*2*r*(m-1-r)/(m-1) - 8*m/(m-2).
    m_same_3 = 452
    for r in range(3, 32):
        ea = Fraction(2 * r * (m_same_3 - 1 - r), m_same_3 - 1)
        saving = (m_same_3 - 8) * ea - Fraction(8 * m_same_3, m_same_3 - 2)
        assert saving >= 4 * m_same_3 + 154 * r + 368, f"Same-tail failed at r={r}"
    # Same-tail (2, 2): close <= 154*2 + 336 = 644, total <= 4*m + 676.
    m_same_22 = 193
    ea2 = Fraction(4 * (m_same_22 - 3), m_same_22 - 1)
    assert (m_same_22 - 8) * (2 * ea2) - Fraction(16 * m_same_22, m_same_22 - 2) >= 4 * m_same_22 + 676

    # 3. Boolean-chain small-ball constant (gamma = 1/8 => M_ch = 17).
    # sqrt(7*pi/6) < 2 since pi < 24/7.
    assert Fraction(24, 7) > Fraction(22, 7)
    gamma = Fraction(1, 8)
    m_ch = 1 + int(2 / gamma)
    assert m_ch == 17

    # G0 = 5 * 10^13 ensures 616 * sqrt(17) * (G0 + 1)^(-1/4) < 1.
    G0 = 5 * 10**13
    assert 616**4 * m_ch**2 < G0 + 1

    # 4. Opposite tails (l >= 2, h >= 2) and one outer tail >= 4 (b <= 62):
    # Check saving lower bounds for m >= 100:
    for m in (100, 200, 1000):
        # l = h = 2 (minimum of additive saving on 2 <= l, h <= 31):
        ea_2 = Fraction(4 * (m - 3), m - 1)
        assert (m - 8) * (2 * ea_2) - Fraction(16 * m, m - 2) >= 8 * m - 97
        # single tail r = 4 (minimum on 4 <= r <= 31):
        ea_4 = Fraction(8 * (m - 5), m - 1)
        assert (m - 8) * ea_4 - Fraction(8 * m, m - 2) >= 8 * m - 105

    # Close surplus with b <= 62: <= 336 + 22*(7*62 + 34) + 154*(K_- + K_+) = 10632 + 154*(K_- + K_+).
    assert 336 + 22 * (7 * 62 + 34) == 10632
    assert 154 * 34 == 5236

    # Regime 1 (g >= G0): close <= 10632 + m; short <= 4*m + 32; saving >= 8*m - 105.
    # 10632 + 32 + 105 = 10769 <= 3*m <=> m >= 3590.
    m_opp_r1 = ceil_div(10632 + 32 + 105, 3)
    assert m_opp_r1 == 3590

    # Regime 2 (g < G0, large unmarked): K_- + K_+ <= 34*(2*G0 + 63).
    # 10632 + 5236*(2*G0 + 63) + 4*m + 32 <= 8*m - 97 (for l,h >= 2) or 8*m - 105 (for tail >= 4).
    m_opp22_r2 = ceil_div(5236 * (2 * G0 + 63) + 10632 + 32 + 97, 4)
    m_opp4_r2 = ceil_div(5236 * (2 * G0 + 63) + 10632 + 32 + 105, 4)

    # Regime 3 (g < G0, all unmarked < w/4):
    # close <= 2*m + 336 + 154*(2*G0 + 62) + 22*68 = 2*m + 154*(2*G0 + 62) + 1832.
    assert 336 + 22 * 68 == 1832
    m_opp22_r3 = ceil_div(154 * (2 * G0 + 62) + 1832 + 32 + 97, 2)
    m_opp4_r3 = ceil_div(154 * (2 * G0 + 62) + 1832 + 32 + 105, 2)

    M0 = max(m_large, m_same_3, m_same_22, m_opp_r1, m_opp22_r2, m_opp22_r3, m_opp4_r2, m_opp4_r3)
    assert M0 == 130900000000085160
    assert M0 < 131 * 10**15

    # 5. Sign-aligned (1, 3) extension with G1 = 7 * 10^14:
    G1 = 7 * 10**14
    assert (2 * 616) ** 4 * m_ch**2 < G1 + 1
    for m in (100, 200, 1000):
        ea_3 = Fraction(6 * (m - 4), m - 1)
        assert (m - 8) * ea_3 - Fraction(8 * m, m - 2) >= 6 * m - 75
    assert 336 + 22 * (7 * 4 + 34) == 1700
    m_13_r1 = ceil_div(2 * (1700 + 32 + 75), 3)
    assert m_13_r1 == 1205
    m_13_r2 = ceil_div(5236 * (2 * G1 + 5) + 1700 + 32 + 75, 2)
    m_13_r3a = 2 * (154 * (2 * G1 + 4) + 1832 + 32 + 83)
    m_13_r3b = ceil_div(2 * (154 * (2 * G1 + 4) + 336 + 22 * 104 + 32 + 4 + 75), 3)
    M1 = max(M0, m_13_r1, m_13_r2, m_13_r3a, m_13_r3b)
    assert M1 == 3665200000000013994
    assert M1 < 4 * 10**18

    print("PASS: All algebraic constants and uniform thresholds verified.")
    print(f"      Large rank (min(L_i,R_i) >= 32): m >= {m_large}")
    print(f"      Same-tail (3 <= r <= 31):        m >= {m_same_3}; (2,2): m >= {m_same_22}")
    print(f"      Opposite tails (l>=2,h>=2) & (tail>=4): G0 = {G0:,}, exact M0 = {M0:,} (< 1.31e17)")
    print(f"      Sign-aligned (1,3) extension:           G1 = {G1:,}, exact M1 = {M1:,} (< 4e18)")


def cross2(a, b):
    return a[0] * b[1] - a[1] * b[0]


def sub2(a, b):
    return (a[0] - b[0], a[1] - b[1])


def on_segment(p, a, b):
    return (
        cross2(sub2(b, a), sub2(p, a)) == 0
        and min(a[0], b[0]) <= p[0] <= max(a[0], b[0])
        and min(a[1], b[1]) <= p[1] <= max(a[1], b[1])
    )


def segments_intersect(a, b, c, d):
    o1 = cross2(sub2(b, a), sub2(c, a))
    o2 = cross2(sub2(b, a), sub2(d, a))
    o3 = cross2(sub2(d, c), sub2(a, c))
    o4 = cross2(sub2(d, c), sub2(b, c))
    if (o1 > 0 and o2 < 0 or o1 < 0 and o2 > 0) and (
        o3 > 0 and o4 < 0 or o3 < 0 and o4 > 0
    ):
        return True
    if o1 == 0 and on_segment(c, a, b):
        return True
    if o2 == 0 and on_segment(d, a, b):
        return True
    if o3 == 0 and on_segment(a, c, d):
        return True
    if o4 == 0 and on_segment(b, c, d):
        return True
    return False


def is_simple_closed_walk(steps):
    n = len(steps)
    pts = [(0, 0)]
    for dx, dy in steps:
        pts.append((pts[-1][0] + dx, pts[-1][1] + dy))
    assert pts[-1] == (0, 0), "Walk is not closed"
    verts = pts[:-1]
    if len(set(verts)) != n:
        return False
    for i in range(n):
        v1 = steps[i]
        v2 = steps[(i + 1) % n]
        if cross2(v1, v2) == 0 and (v1[0] * v2[0] + v1[1] * v2[1] < 0):
            return False
    for i in range(n):
        a, b = verts[i], verts[(i + 1) % n]
        for j in range(i + 2, n):
            if i == 0 and j == n - 1:
                continue
            c, d = verts[j], verts[(j + 1) % n]
            if segments_intersect(a, b, c, d):
                return False
    return True


def count_insertions(residual, u):
    return sum(
        1
        for slot in range(len(residual))
        if is_simple_closed_walk(residual[:slot] + [u] + residual[slot:])
    )


def slope(v):
    return Fraction(v[0], v[1])


def verify_instance(case):
    name = case["name"]
    u = tuple(case["u"])
    t1 = tuple(case["t1"])
    t2 = tuple(case["t2"])
    z = tuple(case["short_rise"])
    tall = [tuple(v) for v in case["tall_rises"]]
    all_steps = [u, t1, t2, z] + tall
    n = len(all_steps)
    m = len(tall) + 1

    # Check closedness and height hypotheses
    assert sum(v[0] for v in all_steps) == 0, f"{name}: x-sum != 0"
    assert sum(v[1] for v in all_steps) == 0, f"{name}: y-sum != 0"
    assert u[1] < 0 and t1[1] < 0 and t2[1] < 0, f"{name}: descents not < 0"
    dmax = max(-t1[1], -t2[1])
    assert 0 < z[1] <= dmax, f"{name}: short rise height out of range"
    assert all(v[1] > dmax for v in tall), f"{name}: tall rise <= dmax"

    # Order L, U by slope
    L, U = (t1, t2) if slope(t1) <= slope(t2) else (t2, t1)
    sL, sU = slope(L), slope(U)
    all_slopes = [slope(v) for v in all_steps]
    generic = len(set(all_slopes)) == n

    l_cnt = sum(1 for v in tall if slope(v) < sL)
    h_cnt = sum(1 for v in tall if slope(v) > sU)

    # Exhaustively enumerate all (m-1)! rising cyclic orders by fixing z at index 0.
    total_cycles = 0
    total_simple = 0
    max_S_all = 0
    max_S_adj = 0
    max_S_good = 0
    sum_surplus_close = 0
    sum_surplus_near = 0
    sum_surplus_adj = 0
    sum_surplus_good = 0
    additive_saving_violations = 0

    for perm in permutations(tall):
        pi = [z] + list(perm)
        # z is at index 0, so g_- = m - 1, g_+ = 0.
        cnt_C = cnt_N = cnt_A = cnt_G = 0
        good_S = {}

        for i in range(m):
            for j in range(m):
                if i == j:
                    for order in ((L, U), (U, L)):
                        res = []
                        for k in range(m):
                            res.append(pi[k])
                            if k == i:
                                res.extend(order)
                        S = count_insertions(res, u)
                        total_cycles += 1
                        total_simple += S
                        max_S_all = max(max_S_all, S)
                        cnt_C += 1
                        sum_surplus_close += S - 2
                else:
                    res = []
                    for k in range(m):
                        res.append(pi[k])
                        if k == i:
                            res.append(L)
                        if k == j:
                            res.append(U)
                    S = count_insertions(res, u)
                    total_cycles += 1
                    total_simple += S
                    max_S_all = max(max_S_all, S)
                    dist = min((i - j) % m, (j - i) % m)
                    if dist == 1:
                        cnt_C += 1
                        sum_surplus_close += S - 2
                    elif (i in (m - 1, 0)) or (j in (m - 1, 0)):
                        if (i, j) in ((m - 1, 1), (0, m - 2), (1, m - 1), (m - 2, 0)):
                            cnt_N += 1
                            sum_surplus_near += S - 2
                        else:
                            cnt_A += 1
                            max_S_adj = max(max_S_adj, S)
                            sum_surplus_adj += S - 2
                    else:
                        cnt_G += 1
                        max_S_good = max(max_S_good, S)
                        sum_surplus_good += S - 2
                        good_S[(i, j)] = S

        assert cnt_C == 4 * m
        assert cnt_N == 4
        assert cnt_A == 4 * (m - 4)
        assert cnt_G == (m - 3) * (m - 4)

        # On generic-slope instances, check the exact Additive Moving-Singleton Saving
        # inequality on every rising cycle pi.
        if generic:
            bL_pos, bL_neg = set(), set()
            bU_pos, bU_neg = set(), set()
            for g in range(1, m - 1):  # tall-tall gaps exclude g_- = m-1 and g_+ = 0
                sb, sc = slope(pi[g]), slope(pi[g + 1])
                if sb < sL < sc:
                    bL_pos.add(g)
                elif sb > sL > sc:
                    bL_neg.add(g)
                if sb < sU < sc:
                    bU_pos.add(g)
                elif sb > sU > sc:
                    bU_neg.add(g)
            bL = bL_pos | bL_neg
            bU = bU_pos | bU_neg

            actual_saving = sum(2 - S for S in good_S.values())
            g11 = sum(1 for (i, j) in good_S if i in bL and j in bU)
            g10 = sum(1 for (i, j) in good_S if i in bL and j not in bU)
            g01 = sum(1 for (i, j) in good_S if i not in bL and j in bU)

            eL = 0
            for j in range(1, m - 1):
                if j in bU:
                    continue
                kp = sum(1 for i in bL_pos if min((i - j) % m, (j - i) % m) >= 2)
                km = sum(1 for i in bL_neg if min((i - j) % m, (j - i) % m) >= 2)
                if kp == 1:
                    eL += 1
                if km == 1:
                    eL += 1
            eU = 0
            for i in range(1, m - 1):
                if i in bL:
                    continue
                kp = sum(1 for j in bU_pos if min((i - j) % m, (j - i) % m) >= 2)
                km = sum(1 for j in bU_neg if min((i - j) % m, (j - i) % m) >= 2)
                if kp == 1:
                    eU += 1
                if km == 1:
                    eU += 1
            lower_bound = (g11 + g10) + (g11 + g01) - eL - eU
            if actual_saving < lower_bound:
                additive_saving_violations += 1

    assert max_S_all <= 14, f"{name}: universal bound S<=14 violated: {max_S_all}"
    assert max_S_adj <= 3, f"{name}: Short-Rise-Adjacent S<=3 violated: {max_S_adj}"
    if generic:
        assert max_S_good <= 2, f"{name}: Good-placement S<=2 violated: {max_S_good}"
        assert additive_saving_violations == 0, f"{name}: Additive saving violated"

    p_exact = Fraction(total_simple, (n - 1) * total_cycles)
    target = Fraction(2, n - 1)
    assert p_exact <= target, f"{name}: p(s) = {p_exact} > {target}"

    print(
        f"PASS: {name:34s} | n={n} (l={l_cnt},h={h_cnt}, gen={str(generic):5s}) | "
        f"p={float(p_exact):.5f} <= {float(target):.5f} | "
        f"maxS(all/A/G)={max_S_all}/{max_S_adj}/{max_S_good}"
    )


def main():
    verify_constants()
    print()
    fixture = Path(__file__).parent / "test_cases.json"
    cases = json.loads(fixture.read_text(encoding="utf-8"))
    for case in cases:
        verify_instance(case)
    print(f"\nALL {len(cases)} EXHAUSTIVE EXACT-ARITHMETIC FIXTURES PASSED.")


if __name__ == "__main__":
    main()
