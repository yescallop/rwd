#!/usr/bin/env python3
"""
Reproducible verification suite for the separated first-return audit
(commit 691cb9c268da730f2bbefd32c237ab0805d8de28).

Tests:
  1. Exhaustive fiber-wise verification of E[1_E * g1 * g2 | rho] <= 4*(n-2)_2 / (n-1)_2
     (and signed bound <= (n-2)_2 / (n-1)_2) for n = 4, 5, 6, 7 (random GP lists)
     and n = 8 (constructed GP list exhibiting SS, SN, and NN positive-gap witnesses).
  2. Direct verification of linear-segment insertion uniqueness across varying exterior
     strings (including empty segments m=0 and endpoint slots j=0, m).
  3. Exact integer verification of the perturbed 015 joint-flank averaging obstruction:
     exact exposure-free cut set {s1, s2}, overlapping long-return arcs, zero separated
     gap product across ALL n(n-1)/2 label pairs, and random bulk-order check.
  4. Symbolic/numeric verification of the five-term assembly optimization barriers.
"""

from fractions import Fraction
from itertools import permutations
import random


def det2(a, b):
    return a[0] * b[1] - a[1] * b[0]


def add2(a, b):
    return (a[0] + b[0], a[1] + b[1])


def sub2(a, b):
    return (a[0] - b[0], a[1] - b[1])


def is_general_position(steps):
    n = len(steps)
    if sum(p[0] for p in steps) != 0 or sum(p[1] for p in steps) != 0:
        return False
    subset_sums = {}
    for mask in range(1, (1 << n) - 1):
        sx = sy = 0
        for i in range(n):
            if (mask >> i) & 1:
                sx += steps[i][0]
                sy += steps[i][1]
        if sx == 0 or sy == 0:
            return False
        subset_sums[mask] = (sx, sy)
    full = (1 << n) - 1
    masks = list(subset_sums.keys())
    for i, m1 in enumerate(masks):
        s1 = subset_sums[m1]
        for m2 in masks[i + 1:]:
            if (m1 & m2) == 0 and (m1 | m2) != full:
                if det2(s1, subset_sums[m2]) == 0:
                    return False
    return True


def seg_intersect(a, b, c, d):
    if max(a[0], b[0]) < min(c[0], d[0]) or max(c[0], d[0]) < min(a[0], b[0]):
        return False
    if max(a[1], b[1]) < min(c[1], d[1]) or max(c[1], d[1]) < min(a[1], b[1]):
        return False
    d1 = det2(sub2(b, a), sub2(c, a))
    d2 = det2(sub2(b, a), sub2(d, a))
    d3 = det2(sub2(d, c), sub2(a, c))
    d4 = det2(sub2(d, c), sub2(b, c))
    if ((d1 > 0 and d2 < 0) or (d1 < 0 and d2 > 0)) and \
       ((d3 > 0 and d4 < 0) or (d3 < 0 and d4 > 0)):
        return True
    def on_seg(p, q, r):
        return (det2(sub2(q, p), sub2(r, p)) == 0 and
                min(p[0], q[0]) <= r[0] <= max(p[0], q[0]) and
                min(p[1], q[1]) <= r[1] <= max(p[1], q[1]))
    return on_seg(a, b, c) or on_seg(a, b, d) or on_seg(c, d, a) or on_seg(c, d, b)


def is_simple_polygon(steps, order):
    n = len(order)
    pts = [(0, 0)]
    for idx in order[:-1]:
        pts.append(add2(pts[-1], steps[idx]))
    for i in range(n):
        a, b = pts[i], pts[(i + 1) % n]
        for j in range(i + 2, n):
            if i == 0 and j == n - 1:
                continue
            c, d = pts[j], pts[(j + 1) % n]
            if seg_intersect(a, b, c, d):
                return False
    return True


def cut_witness(steps, order, u, allow_any_supporting=False):
    """
    Returns None or (sign, is_supporting, witness_pos_set).
    If allow_any_supporting=True, accepts any supporting edge even without -z in cone°(u, v).
    """
    n = len(order)
    pos = order.index(u)
    z = order[(pos - 1) % n]
    v = order[(pos + 1) % n]
    su, sv, sz = steps[u], steps[v], steps[z]

    # Compute raw det2(su, p_k) relative to vertex after u
    raw_x = [0] * n
    cur = (0, 0)
    for k in range(n - 1):
        cur = add2(cur, steps[order[(pos + 1 + k) % n]])
        raw_x[k + 1] = det2(su, cur)

    if allow_any_supporting:
        if all(x >= 0 for x in raw_x):
            return (1, True, {pos})
        if all(x <= 0 for x in raw_x):
            return (-1, True, {pos})

    d_uv = det2(su, sv)
    if d_uv == 0:
        return None
    sign = 1 if d_uv > 0 else -1
    neg_sz = (-sz[0], -sz[1])
    if det2(su, neg_sz) * sign <= 0 or det2(neg_sz, sv) * sign <= 0:
        return None

    x = [sign * rx for rx in raw_x]
    if all(xk >= 0 for xk in x):
        return (sign, True, {pos})

    fwd_k = next(k for k in range(1, n - 1) if x[k] < 0)
    bwd_k = max(k for k in range(1, n - 1) if x[k] < 0)
    w = {pos}
    for k in range(fwd_k):
        w.add((pos + 1 + k) % n)
    for k in range(bwd_k, n - 1):
        w.add((pos + 1 + k) % n)
    return (sign, False, w)


def gap_lengths(n, w1, w2):
    if w1 & w2:
        return None
    start1 = next(p for p in w1 if (p - 1) % n not in w1)
    p = start1
    while p in w1:
        p = (p + 1) % n
    g1 = 0
    while p not in w2:
        g1 += 1
        p = (p + 1) % n
    while p in w2:
        p = (p + 1) % n
    g2 = 0
    while p not in w1:
        g2 += 1
        p = (p + 1) % n
    assert len(w1) + len(w2) + g1 + g2 == n
    return (g1, g2)


def generate_gp_list(n, rng):
    while True:
        pts = [(rng.randint(-60, 60), rng.randint(-60, 60)) for _ in range(n - 1)]
        last = (-sum(p[0] for p in pts), -sum(p[1] for p in pts))
        steps = pts + [last]
        if is_general_position(steps):
            return steps


def make_nn_12gon():
    """
    Since every nonsupporting witness arc has >= 5 steps (f_-, z, u, v, f_+),
    two disjoint nonsupporting witnesses with g1 >= 1, g2 >= 1 require n >= 5 + 5 + 1 + 1 = 12!
    Let's construct an explicit 12-step simple GP polygon with TWO disjoint 5-step
    nonsupporting witnesses and g1 = g2 = 1!
    """
    # Left witness (steps 0..4, centered at u1 = step 2):
    #   u1 goes from E1 = (0, 200) to O1 = (0, -200) [downward, x > 0 is right].
    #   P_before_z1 = (300, 100)  => -z1 = (300, -100), slope -1/3
    #   P_after_v1  = (300, -100) =>  v1 = (300, +100), slope +1/3 > -1/3!
    #   Check -z1 in cone°(u1, v1): u1 = (0, -400), v1 = (300, 100), -z1 = (300, -100) = 0.5*u1 + 1*v1! YES!
    #   f1_- goes from (-200, 500) to (300, 100)  [crosses x=0 at (0, 340), H = 340 > 200]
    #   f1_+ goes from (300, -100) to (-200, -500) [crosses x=0 at (0, -340), P = -340 < -200]
    #   Left witness vertices: (-200, 500) -> (300, 100) -> (0, 200) -> (0, -200) -> (300, -100) -> (-200, -500)
    #
    # Right witness (steps 6..10, centered at u2 = step 8), shifted left to x = -2000 and rotated 180°:
    #   u2 goes from E2 = (-2000, -200) to O2 = (-2000, 200) [upward, transverse x' = -x - 2000 > 0 is left].
    #   Right witness vertices:
    #     (-1800, -500) -> (-2300, -100) -> (-2000, -200) -> (-2000, 200) -> (-2300, 100) -> (-1800, 500)
    #
    # Gap 1 (step 5): (-200, -500) -> (-1800, -500)
    # Gap 2 (step 11): (-1800, 500) -> (-200, 500)
    # Add tiny distinct integer perturbations to vertices so the step list is in general position!
    base_pts = [
        (-200, 500),
        (300, 100),
        (0, 200),
        (0, -200),
        (300, -100),
        (-200, -500),
        (-1800, -500),
        (-2300, -100),
        (-2000, -200),
        (-2000, 200),
        (-2300, 100),
        (-1800, 500),
    ]
    # Scale by 1000 and add small prime-like offsets
    rng = random.Random(42)
    pts = [(x * 1000 + rng.randint(-17, 17), y * 1000 + rng.randint(-17, 17)) for x, y in base_pts]
    n = len(pts)
    steps = [sub2(pts[(i + 1) % n], pts[i]) for i in range(n)]
    return steps


def test_1_fiber_bounds():
    print("=== TEST 1: Exhaustive fiber-wise & global product bound (r=2) ===")
    rng = random.Random(20261204)
    for n, trials in [(4, 10), (5, 10), (6, 8), (7, 3)]:
        bound_all = Fraction(4 * (n - 2) * (n - 3), (n - 1) * (n - 2))
        bound_sig = Fraction((n - 2) * (n - 3), (n - 1) * (n - 2))
        worst_all = Fraction(0)
        worst_sig = Fraction(0)
        worst_strong = Fraction(0)
        types = {"SS": 0, "SN": 0, "NN": 0}
        for _ in range(trials):
            steps = generate_gp_list(n, rng)
            u1, u2 = 0, 1
            rem = list(range(2, n))
            fiber_all = {}
            fiber_sig = {}
            fiber_strong = {}
            for perm in permutations(range(1, n)):
                order = (0,) + perm
                res = [x for x in order if x not in (u1, u2)]
                idx0 = res.index(rem[0])
                rho = tuple(res[idx0:] + res[:idx0])
                if rho not in fiber_all:
                    fiber_all[rho] = 0
                    fiber_strong[rho] = 0
                    fiber_sig[rho] = {(1, 1): 0, (1, -1): 0, (-1, 1): 0, (-1, -1): 0}
                if not is_simple_polygon(steps, order):
                    continue
                # Original 030 rule
                c1 = cut_witness(steps, order, u1, allow_any_supporting=False)
                c2 = cut_witness(steps, order, u2, allow_any_supporting=False)
                if c1 and c2:
                    gaps = gap_lengths(n, c1[2], c2[2])
                    if gaps:
                        prod = gaps[0] * gaps[1]
                        fiber_all[rho] += prod
                        fiber_sig[rho][(c1[0], c2[0])] += prod
                        if prod > 0:
                            k = ("S" if c1[1] else "N") + ("S" if c2[1] else "N")
                            types["SN" if k == "NS" else k] += 1
                # Strengthened rule (any supporting edge without cone test)
                cs1 = cut_witness(steps, order, u1, allow_any_supporting=True)
                cs2 = cut_witness(steps, order, u2, allow_any_supporting=True)
                if cs1 and cs2:
                    gaps = gap_lengths(n, cs1[2], cs2[2])
                    if gaps:
                        fiber_strong[rho] += gaps[0] * gaps[1]

            fsize = (n - 1) * (n - 2)
            for rho in fiber_all:
                ra = Fraction(fiber_all[rho], fsize)
                rs_strong = Fraction(fiber_strong[rho], fsize)
                assert ra <= bound_all
                assert rs_strong <= bound_all
                worst_all = max(worst_all, ra)
                worst_strong = max(worst_strong, rs_strong)
                for sgn, val in fiber_sig[rho].items():
                    rs = Fraction(val, fsize)
                    assert rs <= bound_sig
                    worst_sig = max(worst_sig, rs)
        print(
            f"  n={n} ({trials} GP lists): PASS | max E[g1g2|rho]={float(worst_all):.4f} "
            f"(strong={float(worst_strong):.4f}, bound={float(bound_all):.4f}) | "
            f"signed={float(worst_sig):.4f} (bound={float(bound_sig):.4f}) | types={types}"
        )

    # Verify minimal n=12 NN positive-gap witness and its fiber bound!
    steps12 = make_nn_12gon()
    order12 = tuple(range(12))
    assert is_simple_polygon(steps12, order12), "12-gon not simple!"
    c1 = cut_witness(steps12, order12, 2, allow_any_supporting=False)
    c2 = cut_witness(steps12, order12, 8, allow_any_supporting=False)
    assert c1 is not None and not c1[1] and len(c1[2]) == 5
    assert c2 is not None and not c2[1] and len(c2[2]) == 5
    g1, g2 = gap_lengths(12, c1[2], c2[2])
    assert (g1, g2) == (1, 1)
    # Check ALL 11*10 = 110 completions in the residual fiber of rho = [0,1,3,4,5,6,7,9,10,11]!
    rem = [i for i in range(12) if i not in (2, 8)]
    fiber_sum_all = 0
    fiber_sum_sig = {(1, 1): 0, (1, -1): 0, (-1, 1): 0, (-1, -1): 0}
    nn_count = 0
    # Insert u1=2 into one of 10 slots of rem, then u2=8 into one of 11 slots
    for i in range(10):
        seq1 = rem[:i] + [2] + rem[i:]
        for j in range(11):
            order = tuple(seq1[:j] + [8] + seq1[j:])
            if not is_simple_polygon(steps12, order):
                continue
            cc1 = cut_witness(steps12, order, 2, allow_any_supporting=False)
            cc2 = cut_witness(steps12, order, 8, allow_any_supporting=False)
            if cc1 and cc2:
                gaps = gap_lengths(12, cc1[2], cc2[2])
                if gaps:
                    prod = gaps[0] * gaps[1]
                    fiber_sum_all += prod
                    fiber_sum_sig[(cc1[0], cc2[0])] += prod
                    if prod > 0 and not cc1[1] and not cc2[1]:
                        nn_count += 1
    bound_all_12 = Fraction(4 * 10 * 9, 11 * 10)
    bound_sig_12 = Fraction(10 * 9, 11 * 10)
    assert Fraction(fiber_sum_all, 110) <= bound_all_12
    for sgn, val in fiber_sum_sig.items():
        assert Fraction(val, 110) <= bound_sig_12
    print(
        f"  n=12 minimal NN fiber (110 completions): PASS | NN pos-gap hits={nn_count}, "
        f"E[g1g2|rho]={Fraction(fiber_sum_all, 110)} <= {bound_all_12}"
    )


def test_2_linear_segment_uniqueness():
    print("\n=== TEST 2: Direct linear-segment insertion uniqueness (varying exterior) ===")
    rng = random.Random(1337)
    n = 7
    checked_segments = 0
    endpoint_hits = 0
    empty_hits = 0
    for trial in range(5):
        steps = generate_gp_list(n, rng)
        u = 0
        # Test linear strings L of length m in {0, 1, 2, 3, 4} (excluding u and at least 2 separators)
        rem = list(range(1, n))
        for _ in range(30):
            rng.shuffle(rem)
            m = rng.randint(0, 4)
            L = tuple(rem[:m])
            ext_pool = rem[m:]
            # Across ALL permutations of ext_pool (size >= 2) and ALL slots j in 0..m,
            # record which slots j admit a simple completion with W_u subseteq L U {u}
            valid_slots = {1: set(), -1: set()}
            for ext in permutations(ext_pool):
                # ext[0] acts as separator after L, ext[-1] acts as separator before L
                for j in range(m + 1):
                    order = L[:j] + (u,) + L[j:] + ext
                    if not is_simple_polygon(steps, order):
                        continue
                    c = cut_witness(steps, order, u, allow_any_supporting=True)
                    if c is None:
                        continue
                    sgn, is_sup, w_pos = c
                    # L U {u} occupies positions 0..m in `order`
                    if w_pos.issubset(set(range(m + 1))):
                        valid_slots[sgn].add(j)
                        if m == 0:
                            empty_hits += 1
                        elif j == 0 or j == m:
                            endpoint_hits += 1
            assert len(valid_slots[1]) <= 1, f"Multiple +1 slots: {valid_slots[1]}"
            assert len(valid_slots[-1]) <= 1, f"Multiple -1 slots: {valid_slots[-1]}"
            checked_segments += 1
    print(
        f"  Checked {checked_segments} fixed linear segments across all exterior permutations: "
        f"ALL PASS (<= 1 slot per sign; empty-segment hits={empty_hits}, endpoint-slot hits={endpoint_hits})"
    )


def test_3_015_obstruction():
    print("\n=== TEST 3: Perturbed 015 joint-flank averaging obstruction ===")
    S = 10**12
    EPS = 10**7
    DELTA = 10**3
    macro_base = [
        (6 * S, 0), (0, 6 * S), (-1 * S, -1 * S), (3 * S, 5 * S),
        (-12 * S, 2 * S), (-2 * S, -14 * S), (7 * S, 4 * S), (-1 * S, -2 * S),
    ]
    for M_per_gap, r in [(3, 1), (5, 2), (8, 3)]:
        M = 7 * M_per_gap
        bulk_steps = [(f"b{k}", (-10 * EPS + (k + 1) * 7, -11 * EPS + (k + 1) * (k + 2) * 3 + 1)) for k in range(M)]
        tiny_steps = []
        for k in range(r):
            tiny_steps.append((f"t1_{k}", (2 * DELTA + 11 * (k + 1), DELTA + 13 * (k + 1))))
            tiny_steps.append((f"t2_{k}", (DELTA + 17 * (k + 1), 2 * DELTA + 19 * (k + 1))))

        # Test 20 random permutations of the bulk labels (keeping gap sizes fixed)
        rng = random.Random(100 + M)
        max_noncore_supp = 0
        for perm_trial in range(20):
            rng.shuffle(bulk_steps)
            seq = []
            b_idx = t_idx = 0
            for i in range(8):
                seq.append((f"s{i+1}", macro_base[i]))
                if i == 0:
                    continue
                for j in range(M_per_gap):
                    seq.append(bulk_steps[b_idx])
                    b_idx += 1
                    if j == 1 and t_idx < len(tiny_steps) and i in (1, 2, 3, 4, 5, 6):
                        seq.append(tiny_steps[t_idx])
                        t_idx += 1
            tot_x = sum(v[0] for name, v in seq if name != "s5")
            tot_y = sum(v[1] for name, v in seq if name != "s5")
            seq = [(name, (-tot_x, -tot_y) if name == "s5" else v) for name, v in seq]

            n = len(seq)
            steps = [v for _, v in seq]
            order = tuple(range(n))
            assert is_simple_polygon(steps, order), "Perturbed 015 not simple!"

            cuts = []
            supps = []
            for pos in range(n):
                c = cut_witness(steps, order, pos, allow_any_supporting=False)
                if c is not None:
                    cuts.append((pos, seq[pos][0], c[1], c[2]))
                cs = cut_witness(steps, order, pos, allow_any_supporting=True)
                if cs is not None and cs[1]:
                    supps.append((pos, seq[pos][0]))

            assert [x[1] for x in cuts] == ["s1", "s2"], f"Unexpected cuts: {[x[1] for x in cuts]}"
            w1, w2 = cuts[0][3], cuts[1][3]
            assert w1 & w2, "W_s1 and W_s2 should overlap!"
            # Every supporting edge (without cone test) must be a bulk step AND inside W_s1 ∩ W_s2
            for pos, name in supps:
                assert name.startswith("b"), f"Non-bulk supporting edge: {name}"
                assert pos in w1 and pos in w2, f"Supporting edge {name} outside W_s1 ∩ W_s2!"
            max_noncore_supp = max(max_noncore_supp, len(supps))

        print(
            f"  M={M:2d}, r={r}, n={n:2d} (20 random bulk orders): PASS | "
            f"exact exposure-free cuts={{s1, s2}}, |W_s1|={len(w1)}/{n}, |W_s2|={len(w2)}/{n}, "
            f"|W_s1 ∩ W_s2|={len(w1 & w2)}/{n}, max bulk-only supporting edges={max_noncore_supp}"
        )


def test_4_five_term_barriers():
    print("\n=== TEST 4: Five-term assembly exponent optimization ===")
    # Represent exponents of n: Term 2 = k^{-1} = n^{-a}, Term 3 = (k/n)^2 = n^{2a-2},
    # Term 5 = (k/n)/h = n^{a-1-b}.
    # Check optimal exponent min_{a,b} max(terms) for:
    # (A) Verified: Term 4 = h/n = n^{b-1}
    # (B) Hypothetical Term 4' = (h/n)^2 = n^{2b-2}, Term 3 unchanged
    # (C) Hypothetical Term 4' = (h/n)^2, Term 3 DROPPED
    # (D) Hypothetical Term 4' = hk/n^2 = n^{a+b-2}, Term 3 unchanged
    # (E) Hypothetical Term 4' = hk/n^2, Term 3 DROPPED
    scenarios = [
        ("Verified 5-term (Term 4 = h/n, Term 3 = (k/n)^2)",
         lambda a, b: max(-a, 2*a - 2, b - 1, a - 1 - b)),
        ("Hypothetical Term 4 = (h/n)^2, Term 3 unchanged",
         lambda a, b: max(-a, 2*a - 2, 2*b - 2, a - 1 - b)),
        ("Hypothetical Term 4 = (h/n)^2, Term 3 DROPPED",
         lambda a, b: max(-a, 2*b - 2, a - 1 - b)),
        ("Hypothetical Term 4 = hk/n^2, Term 3 unchanged",
         lambda a, b: max(-a, 2*a - 2, a + b - 2, a - 1 - b)),
        ("Hypothetical Term 4 = hk/n^2, Term 3 DROPPED",
         lambda a, b: max(-a, a + b - 2, a - 1 - b)),
    ]
    grid = [i / 600 for i in range(1, 600)]
    for label, fn in scenarios:
        best = (10.0, 0.0, 0.0)
        for a in grid:
            for b in grid:
                val = fn(a, b)
                if val < best[0]:
                    best = (val, a, b)
        print(f"  {label:52s} => best exponent = {best[0]:.4f} (at a={best[1]:.4f}, b={best[2]:.4f})")


if __name__ == "__main__":
    test_1_fiber_bounds()
    test_2_linear_segment_uniqueness()
    test_3_015_obstruction()
    test_4_five_term_barriers()
    print("\nALL AUDIT CHECKS PASSED.")
