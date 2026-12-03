#!/usr/bin/env python3
"""Reproducible checks for the three-ray intermediate-scale bounds (Theorems 1, 2, 3)
and exact small-n multiset enumerations.

Zero external dependencies (Python 3 standard library only).
"""

from fractions import Fraction
import math


def cross(a, b):
    return a[0] * b[1] - a[1] * b[0]


def seg_intersect(p1, p2, p3, p4):
    def orient(a, b, c):
        return cross((b[0] - a[0], b[1] - a[1]), (c[0] - a[0], c[1] - a[1]))

    def on_seg(a, b, c):
        return (
            min(a[0], b[0]) <= c[0] <= max(a[0], b[0])
            and min(a[1], b[1]) <= c[1] <= max(a[1], b[1])
        )

    o1 = orient(p1, p2, p3)
    o2 = orient(p1, p2, p4)
    o3 = orient(p3, p4, p1)
    o4 = orient(p3, p4, p2)
    if ((o1 > 0 and o2 < 0) or (o1 < 0 and o2 > 0)) and (
        (o3 > 0 and o4 < 0) or (o3 < 0 and o4 > 0)
    ):
        return True
    if o1 == 0 and on_seg(p1, p2, p3):
        return True
    if o2 == 0 and on_seg(p1, p2, p4):
        return True
    if o3 == 0 and on_seg(p3, p4, p1):
        return True
    if o4 == 0 and on_seg(p3, p4, p2):
        return True
    return False


def is_simple(steps):
    n = len(steps)
    pts = [(Fraction(0), Fraction(0))]
    for s in steps:
        pts.append((pts[-1][0] + s[0], pts[-1][1] + s[1]))
    assert pts[-1] == (0, 0)
    for i in range(n):
        for j in range(i + 2, n):
            if i == 0 and j == n - 1:
                continue
            if seg_intersect(pts[i], pts[i + 1], pts[j], pts[j + 1]):
                return False
    for i in range(n):
        a = steps[i]
        b = steps[(i + 1) % n]
        if cross(a, b) == 0 and (a[0] * b[0] + a[1] * b[1] < 0):
            return False
    return True


def numeric_mgf_dp(m, k, L, c):
    """Evaluate the generating-function recurrence in floating-point arithmetic."""
    ec = math.exp(-c)
    dp = [0.0] * (m + 1)
    dp[0] = 1.0
    for _ in range(k):
        pref = [0.0] * (m + 2)
        for i in range(m + 1):
            pref[i + 1] = pref[i] + dp[i]
        ndp = [0.0] * (m + 1)
        for s in range(m + 1):
            hi = s - 1
            lo = max(0, s - L)
            sub = pref[hi + 1] - pref[lo] if hi >= lo else 0.0
            ndp[s] = pref[s + 1] - (1.0 - ec) * sub
        dp = ndp
    return dp[m] / math.comb(m + k - 1, k - 1)


def theorem1_mgf_bound(m, k, L, c):
    n = m + k
    r_star = m / n
    return (3.0 * n / math.sqrt(k)) * math.exp(-k * (1.0 - math.exp(-c)) * r_star * (1.0 - r_star**L))


def check_theorem1():
    print("=== Check 1: Theorem 1 Finite Short-Gap MGF Bound vs Numerical DP ===")
    for (m, d, L) in [(100, 10, 1), (100, 10, 5), (200, 15, 3), (400, 20, 5), (400, 20, 10)]:
        k = 2 * d
        c = d / (8.0 * (2 * d - 1))
        computed = numeric_mgf_dp(m, k, L, c)
        bound = theorem1_mgf_bound(m, k, L, c)
        assert computed <= bound, f"Theorem 1 violated at m={m}, d={d}, L={L}"
        print(
            f"  m={m:3d}, d={d:2d}, L={L:2d}, c={c:.5f}: "
            f"computed={computed:.6f} <= thm1_bound={bound:.6f} [OK]"
        )
    # Check Robbins prefactor constant sqrt(2*pi) * exp(1/8) < 3
    pref_const = math.sqrt(2.0 * math.pi) * math.exp(1.0 / 8.0)
    assert pref_const < 3.0
    print(f"  Robbins prefactor constant sqrt(2*pi)*exp(1/8) = {pref_const:.6f} < 3 [OK]")


def check_theorem2():
    print("=== Check 2: Theorem 2 Exact Margin (0 < delta < min((d-1)/m, 1/d), m >= 10d) ===")
    min_ratio = 1e9
    for d in [3, 4, 5, 10, 20, 50, 100]:
        for mult in [10, 15, 30]:
            m = mult * d
            r = d - 1
            M = m + d + 1
            n = m + 2 * d
            pE1 = Fraction(r * (M - 1), (n - 1) * (n - 2))
            pE12 = Fraction(r * (r - 1) * (M - 1) * (M - 2), (n - 1) * (n - 2) * (n - 3) * (n - 4))
            pR1 = Fraction(d, math.comb(m + d - 1, d - 1))
            spill = Fraction(0)
            for s in range(1, r):
                spill += Fraction(math.comb(2 * s + 1, s) * math.perm(r, s + 1), math.perm(n - 1, s + 1))
            saved = (1 - pR1) * (3 * pE1 - 3 * pE12) - spill
            needed = Fraction(r, n - 1)
            assert saved > needed, f"Theorem 2 failed at d={d}, m={m}"
            ratio = float(saved / needed)
            if ratio < min_ratio:
                min_ratio = ratio
    print(f"  Verified on the sampled pairs with m >= 10d: min(saved / needed) = {min_ratio:.4f} > 1 [OK]")


def check_theorem3():
    print("=== Check 3: Theorem 3 Analytic Margin (d >= 51, m >= 30d, 1 <= L <= (d-2)/6, delta < 1/d) ===")
    min_ratio = 1e9
    checked = 0
    for d in [51, 60, 80, 100, 200]:
        for m in (30 * d, 60 * d, 150 * d, d * (d - 1) * ((d - 2) // 6) + 1):
            max_L = min((d - 2) // 6, (m - 1) // (d * (d - 1)))
            if max_L < 1:
                continue
            n = m + 2 * d
            r = d - 1
            for L in sorted(set([1, max(1, max_L // 2), max_L])):
                eh_lb = d * L * (1.0 - L * (d - 1) / (m + d - 1 - L)) - L
                saved = 0.5 * r * eh_lb / (n - 1)
                cost_low = (L + 1) * (L + 2) / 2.0 * r / (n - 1)
                rho = math.e * (L + 2) * r / (n - 1)
                assert rho < 1.0 / 3.0
                cost_high = (L + 1) * (rho**2) / (1.0 - rho)
                total_cost = cost_low + cost_high
                assert saved > total_cost, f"Theorem 3 failed at d={d}, m={m}, L={L}"
                ratio = saved / total_cost
                if ratio < min_ratio:
                    min_ratio = ratio
                checked += 1
    print(f"  Verified {checked} parameter triples (d >= 51, m >= 30d): min(saved / cost) = {min_ratio:.4f} > 1 [OK]")


def check_prefactor_one_counterexamples():
    print("=== Prefactor-one counterexamples for two-part compositions ===")
    m = 4
    x_counts = [int(i == 1) + int(m - i == 1) for i in range(m + 1)]
    transform = sum(Fraction(1, 2) ** x for x in x_counts) / (m + 1)
    geometric_success = Fraction(2, 3) * Fraction(1, 3)
    predicted = (1 - Fraction(1, 2) * geometric_success) ** 2
    assert transform == Fraction(4, 5) > predicted == Fraction(64, 81)

    m = 2
    x_counts = [int(i == 1) + int(m - i == 1) for i in range(m + 1)]
    transform = sum(Fraction(1, 2) ** x for x in x_counts) / (m + 1)
    marginal_success = Fraction(1, 3)
    predicted = (1 - Fraction(1, 2) * marginal_success) ** 2
    assert transform == Fraction(3, 4) > predicted == Fraction(25, 36)
    print("  Geometric and true-marginal products both fail in exact arithmetic [OK]")


def count_simple_multiset(m, d, delta):
    eB = (Fraction(-1), Fraction(0))
    eA = (Fraction(1, 2), Fraction(1))
    eC = (Fraction(1, 2), Fraction(-1))
    u = (eB[0] * (1 - delta) * m, eB[1] * (1 - delta) * m)
    sB = (eB[0] * delta * m / (d - 1), eB[1] * delta * m / (d - 1))
    sC = (eC[0] * m / d, eC[1] * m / d)
    vecs = {"B": sB, "C": sC, "A": eA}

    simple = 0
    total = 0

    def gen(remB, remC, remA, seq):
        nonlocal simple, total
        if remB == 0 and remC == 0 and remA == 0:
            total += 1
            if is_simple([u] + [vecs[c] for c in seq]):
                simple += 1
            return
        if remB > 0:
            seq.append("B")
            gen(remB - 1, remC, remA, seq)
            seq.pop()
        if remC > 0:
            seq.append("C")
            gen(remB, remC - 1, remA, seq)
            seq.pop()
        if remA > 0:
            seq.append("A")
            gen(remB, remC, remA - 1, seq)
            seq.pop()

    gen(d - 1, d, m, [])
    n = m + 2 * d
    p = Fraction(simple, total)
    return simple, total, (n - 1) * p


def check_small_exact():
    print("=== Check 4: Exact Multiset Simplicity Enumeration (m=4, d=3, n=10) ===")
    for num, den in [(1, 10), (1, 5), (1, 4), (1, 3), (2, 5), (1, 2), (2, 3), (3, 4)]:
        delta = Fraction(num, den)
        s, t, np_val = count_simple_multiset(4, 3, delta)
        assert np_val <= 2
        L = int(min(delta * 4 / 2, Fraction(4, 3)))
        print(f"  delta={str(delta):4s} (L={L}): simple={s:4d}/{t}, (n-1)p = {float(np_val):.6f} <= 2 [OK]")


if __name__ == "__main__":
    check_theorem1()
    check_prefactor_one_counterexamples()
    check_theorem2()
    check_theorem3()
    check_small_exact()
    print("\nALL CHECKS PASSED.")
