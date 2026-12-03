#!/usr/bin/env python3
"""Reproducible checks for triple-sparse structure, Theorem A, obstructions, and Theorem B.

Zero external dependencies (Python 3 standard library only).
"""

from fractions import Fraction
from itertools import combinations, permutations
import math


def cross(a, b):
    return a[0] * b[1] - a[1] * b[0]


def strictly_encloses_origin(u, v, w):
    """Return True iff 0 lies in the open interior of conv(u, v, w)."""
    c1 = cross(u, v)
    c2 = cross(v, w)
    c3 = cross(w, u)
    return (c1 > 0 and c2 > 0 and c3 > 0) or (c1 < 0 and c2 < 0 and c3 < 0)


def count_enclosing_triples_bruteforce(steps):
    return sum(1 for u, v, w in combinations(steps, 3) if strictly_encloses_origin(u, v, w))


def count_enclosing_triples_slope_formula(steps):
    """Exact slope-ordered identity using strict ranks when there are slope ties."""
    P = [Fraction(y, x) for x, y in steps if x > 0]
    N = [Fraction(y, x) for x, y in steps if x < 0]
    assert len(P) + len(N) == len(steps), "Requires x(s_i) != 0"
    B_PNN = sum(
        sum(1 for q in N if q < p) * sum(1 for q in N if q > p)
        for p in P
    )
    B_PPN = sum(
        sum(1 for p in P if p < q) * sum(1 for p in P if p > q)
        for q in N
    )
    return B_PNN + B_PPN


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
    pts = [(0, 0)]
    for s in steps:
        pts.append((pts[-1][0] + s[0], pts[-1][1] + s[1]))
    assert pts[-1] == (0, 0), "Walk is not closed"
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


def check_prop1_slope_identity():
    print("=== Check 1: Exact slope-ordered triple identity (Proposition 1) ===")
    pts = [
        (3, 2), (2, 5), (4, -3), (1, -7),
        (-2, 1), (-3, 4), (-1, -2), (-2, -5), (-1, 3), (-1, 2)
    ]
    assert sum(p[0] for p in pts) == 0 and sum(p[1] for p in pts) == 0
    bf = count_enclosing_triples_bruteforce(pts)
    sf = count_enclosing_triples_slope_formula(pts)
    assert bf == sf, f"Mismatch: bf={bf}, sf={sf}"
    print(f"  Ten-step list with slope ties: brute-force B = {bf}, slope-formula B = {sf} [OK]")


def check_theorem_a_binomial():
    print("=== Check 2: Binomial convexity inequality in Theorem A ===")
    max_ratio = Fraction(0)
    for k in range(2, 51):
        for r in range(1, 31):
            N = k + r - 1
            rhs = math.comb(N, r)
            for R in range(1, k // 2 + 1):
                lhs = math.comb(N - 2 * R, r) + R * (
                    math.comb(N - 2 * R + 2, r) - math.comb(N - 2 * R, r)
                )
                assert lhs <= rhs, f"Failed at k={k}, r={r}, R={R}"
                if R >= 2 and r >= 2:
                    assert lhs < rhs, f"Expected strict at k={k}, r={r}, R={R}"
                    ratio = Fraction(lhs, rhs)
                    if ratio > max_ratio:
                        max_ratio = ratio
    print(f"  Verified for all 2<=k<=50, 1<=r<=30, 1<=R<=k/2 (strict for R>=2, r>=2, max ratio={float(max_ratio):.6f}) [OK]")


def check_theorem_a_exact_enumeration():
    print("=== Check 3: Exact (n-1)! enumeration & per-sigma fiberwise check for Theorem A ===")
    cases = [
        (
            "Depth-3 opp-y R_minus (n=7, k=4, r=2)",
            (-15, 0),
            [(4, 5), (5, 6), (4, -5), (5, -6)],
            [(-1, 1), (-2, -1)],
        ),
        (
            "Depth-3 nonzero sum_y(R_minus) (n=8, k=5, r=2)",
            (-13, 0),
            [(3, 4), (3, 6), (3, -4), (3, -4), (3, -4)],
            [(-1, 1), (-1, 1)],
        ),
        (
            "Depth-4 mixed R_minus (n=8, k=4, r=3)",
            (-13, 0),
            [(4, 5), (4, 6), (4, -5), (4, -6)],
            [(-1, 1), (-1, -1), (-1, 0)],
        ),
        (
            "Perturbed Remark 6.8 (n=8, d=3, k=5, r=2)",
            (-29, 0),
            [(10, 12), (10, 12), (4, -8), (4, -8), (4, -8)],
            [(-2, 1), (-1, -1)],
        ),
    ]

    for name, u, R_plus, R_minus in cases:
        Tx = sum(-z[0] for z in R_minus)
        Ty = sum(abs(z[1]) for z in R_minus)
        assert all(z[0] < 0 for z in R_minus)
        assert all(w[0] > Tx and abs(w[1]) > Ty for w in R_plus)
        pos_slopes = [Fraction(w[1], w[0]) for w in R_plus if w[1] > 0]
        neg_slopes = [Fraction(w[1], w[0]) for w in R_plus if w[1] < 0]
        minus_slopes = [Fraction(z[1], z[0]) for z in R_minus]
        assert max(neg_slopes) < min(minus_slopes) <= max(minus_slopes) < min(pos_slopes)

        steps = [u] + R_plus + R_minus
        assert sum(s[0] for s in steps) == 0 and sum(s[1] for s in steps) == 0
        n = len(steps)
        k, r = len(R_plus), len(R_minus)
        N = k + r - 1

        rem_labels = list(range(k + r))
        rem_vecs = R_plus + R_minus
        fiber_counts = {}
        fiber_totals = {}
        for perm in permutations(rem_labels):
            rp_order = [idx for idx in perm if idx < k]
            pos0 = rp_order.index(0)
            sigma = tuple(rp_order[pos0:] + rp_order[:pos0])
            fiber_totals[sigma] = fiber_totals.get(sigma, 0) + 1
            if is_simple([u] + [rem_vecs[idx] for idx in perm]):
                fiber_counts[sigma] = fiber_counts.get(sigma, 0) + 1

        total_simple = sum(fiber_counts.values())
        total_orders = sum(fiber_totals.values())
        assert total_orders == math.factorial(n - 1)

        for sigma, tot in fiber_totals.items():
            cnt = fiber_counts.get(sigma, 0)
            ys = [R_plus[idx][1] for idx in sigma]
            sc = sum(1 for i in range(k) if ys[i] * ys[(i + 1) % k] < 0)
            assert sc % 2 == 0 and sc >= 2
            R = sc // 2
            bound_num = 2 * math.factorial(r) * (
                math.comb(N - 2 * R, r)
                + R * (math.comb(N - 2 * R + 2, r) - math.comb(N - 2 * R, r))
            )
            assert cnt <= bound_num, f"Fiber bound failed on {name}, sigma={sigma}"
            assert Fraction(cnt, tot) <= Fraction(2, n - 1)

        p = Fraction(total_simple, total_orders)
        print(
            f"  {name}: simple={total_simple}/{total_orders}, "
            f"(n-1)p={float((n-1)*p):.6f} <= 2 (all {len(fiber_totals)} fibers verified) [OK]"
        )


def check_obstructions_and_thresholds():
    print("=== Check 4: Obstructions (Balanced 3-Ray & Strip-Collapse) and 025 Crossover ===")
    d = 10
    m = 100
    A = (-1, 0)
    B = (Fraction(m, 2 * d), Fraction(m, 2 * d))
    C = (Fraction(m, 2 * d), Fraction(-m, 2 * d))
    max_frac = Fraction(0)
    for alpha in range(-10, 11):
        for beta in range(-10, 11):
            if alpha == 0 and beta == 0:
                continue
            mA = abs(alpha * A[0] + beta * A[1])
            mB = abs(alpha * B[0] + beta * B[1])
            mC = abs(alpha * C[0] + beta * C[1])
            total = m * mA + d * mB + d * mC
            frac = max(mA, mB, mC) / total
            if frac > max_frac:
                max_frac = frac
    assert max_frac == Fraction(1, 2 * d)
    print(f"  Balanced 3-ray (d={d}, m={m}): max single-step mass fraction = {max_frac} == 1/(2d) [OK]")

    for d_sc in [3, 4, 5, 6]:
        heights = [Fraction(1, 8 ** (d_sc + i)) for i in range(d_sc**2)]
        closing_correction = 2 * sum(heights)
        steps = []
        for level in range(d_sc):
            height = Fraction(1, 8**level)
            top = 3 * height
            if level == d_sc - 1:
                top += closing_correction
            steps.extend([(1, -height), (1, -2 * height), (-2, top)])
        for height in heights:
            steps.extend([(1, -height), (-1, -height)])
        assert sum(x for x, _ in steps) == sum(y for _, y in steps) == 0
        B_sc = count_enclosing_triples_slope_formula([(y, -x) for x, y in steps])
        assert B_sc == count_enclosing_triples_bruteforce(steps)
        n_sc = len(steps)
        assert B_sc > d_sc**5
        print(f"  Strip-collapse 019 §4 (d={d_sc}, n={n_sc}): B={B_sc} > d^5={d_sc**5}, B/n^2={B_sc/n_sc**2:.3f}")

    first_d = None
    for d0 in range(3, 5000):
        F_d = d0 * (3 + math.log(d0 * (d0 - 1)))
        if d0 / 4 >= 20 * math.log(12 * F_d):
            first_d = d0
            break
    assert first_d == 975
    print(f"  025 range-retaining crossover: first d with d/4 >= 20*ln(12*F(d)) is d = {first_d} [OK]")

    ratio = 6 * math.e / 101
    assert ratio < Fraction(1, 6)
    print(f"  Theorem B empty-gap constant (m >= 100k): 6e/101 = {ratio:.6f} < 1/6 [OK]")


if __name__ == "__main__":
    check_prop1_slope_identity()
    check_theorem_a_binomial()
    check_theorem_a_exact_enumeration()
    check_obstructions_and_thresholds()
    print("\nALL CHECKS PASSED.")
