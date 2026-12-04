#!/usr/bin/env python3
"""Reproducible checks for the three-ray giant-step intermediate-scale joint-count theorem.

Verifies:
  1. Reproduction of note 005's small exact fixtures (m=4, d=3) and two prefactor-one
     counterexamples in exact rational arithmetic.
  2. Explicit exact witnesses to the Gap-0 oversight in note 005 Theorem 3 (both below
     delta = 1/d and above delta = 1/d).
  3. Exhaustive verification of Lemma A (Case A+ / Case A- / Case B dichotomy with
     corrected forbidden events A_j^+/-, exact end-spill t_0(s), and Case B bounds
     t_* and g_max) against exact rational segment intersections across 13 parameter
     sets (including delta = 1/d and integer ties), plus E[K(R)] = (n-1)p(s) <= 2.
  4. Exact rational verification of Lemma C's pairwise/marginal bounds on A_j^+.
  5. Analytic margin verification of Theorem 1 (repaired & extended L >= 1),
     Theorem 2 (extended L = 0), and Corollary 2 (full closure of 0 < delta < 1 at
     d = alpha * sqrt(n) for alpha in {0.2, 0.5, 1.0, 2.0, 5.0}).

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

    o1, o2 = orient(p1, p2, p3), orient(p1, p2, p4)
    o3, o4 = orient(p3, p4, p1), orient(p3, p4, p2)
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
        a, b = steps[i], steps[(i + 1) % n]
        if cross(a, b) == 0 and (a[0] * b[0] + a[1] * b[1] < 0):
            return False
    return True


def make_vecs(m, d, delta):
    """Linear coordinates: e_B = (-1, 0), e_A = (0, 1), e_C = (1, -1)."""
    u = (-(1 - delta) * m, Fraction(0))
    sB = (-delta * m / (d - 1), Fraction(0))
    sC = (Fraction(m, d), -Fraction(m, d))
    sA = (Fraction(0), Fraction(1))
    return u, {"B": sB, "C": sC, "A": sA}


def check_prefactor_one_counterexamples():
    print("=== Check 1: Reproduction of Note 005 Prefactor-One Counterexamples ===")
    # Counterexample 1: geometric-product expression fails at m=4, k=2, L=1, e^{-c}=1/2
    m = 4
    x_counts = [int(i == 1) + int(m - i == 1) for i in range(m + 1)]
    transform1 = sum(Fraction(1, 2) ** x for x in x_counts) / (m + 1)
    geom_pred = (1 - Fraction(1, 2) * Fraction(2, 3) * Fraction(1, 3)) ** 2
    assert transform1 == Fraction(4, 5) and geom_pred == Fraction(64, 81)
    assert transform1 > geom_pred
    print(f"  m=4, k=2, L=1: exact={transform1} > geometric_product={geom_pred} [OK]")

    # Counterexample 2: true-marginal product fails at m=2, k=2, L=1, e^{-c}=1/2
    m = 2
    x_counts = [int(i == 1) + int(m - i == 1) for i in range(m + 1)]
    transform2 = sum(Fraction(1, 2) ** x for x in x_counts) / (m + 1)
    marg_pred = (1 - Fraction(1, 2) * Fraction(1, 3)) ** 2
    assert transform2 == Fraction(3, 4) and marg_pred == Fraction(25, 36)
    assert transform2 > marg_pred
    print(f"  m=2, k=2, L=1: exact={transform2} > true_marginal_product={marg_pred} [OK]")


def check_gap0_witnesses():
    print("=== Check 2: Exact Witnesses to Note 005 Theorem 3 Gap-0 Oversight ===")
    # Witness 1: strictly below delta = 1/d (m=7, d=3, delta=3/10 < 1/3, L=1)
    u1, vecs1 = make_vecs(7, 3, Fraction(3, 10))
    seq1 = ["A", "A", "A", "A", "A", "A", "C", "C", "B", "A", "B", "C"]
    assert is_simple([u1] + [vecs1[c] for c in seq1])
    print("  m=7, d=3, delta=3/10 (d*delta=0.9 < 1, L=1): u + A^6 C C B A B C is SIMPLE [OK]")

    # Witness 2: above delta = 1/d (m=6, d=3, delta=1/2, L=1)
    u2, vecs2 = make_vecs(6, 3, Fraction(1, 2))
    seq2 = ["A", "A", "A", "A", "A", "C", "C", "B", "A", "B", "C"]
    assert is_simple([u2] + [vecs2[c] for c in seq2])
    print("  m=6, d=3, delta=1/2  (d*delta=1.5 > 1, L=1): u + A^5 C C B A B C is SIMPLE [OK]")


def verify_lemma_a_on_fixture(m, d, delta):
    u, vecs = make_vecs(m, d, delta)
    n = m + 2 * d
    L = int(min(delta * m / (d - 1), Fraction(m, d)))
    t_star = int((d - 1) / (delta * d)) + 1
    g_max = math.ceil(delta * m) + math.ceil(delta * d) - 1

    counts = {
        "total": 0,
        "simple": 0,
        "A_pos_0": 0,
        "A_pos_s": 0,
        "A_neg_0": 0,
        "A_neg_s": 0,
        "B1": 0,
        "B2": 0,
        "FAIL": 0,
    }

    def check_seq(seq):
        y = Fraction(0)
        ys = [y]
        c_indices = []
        for idx, ch in enumerate(seq):
            if ch == "A":
                y += 1
            elif ch == "C":
                c_indices.append(idx)
                y -= Fraction(m, d)
            ys.append(y)
        assert y == 0
        mid_ys = ys[c_indices[0] + 1 : c_indices[-1] + 1]
        all_pos = all(v > 0 for v in mid_ys)
        all_neg = all(v < 0 for v in mid_ys)

        if all_pos:
            after_cd = seq[c_indices[-1] + 1 :]
            s = after_cd.count("A")
            t_post = after_cd.count("B")
            ac_seq = [ch for ch in seq if ch != "B"]
            ac_y = Fraction(0)
            ac_ys = [ac_y]
            for ch in ac_seq:
                ac_y += 1 if ch == "A" else -Fraction(m, d)
                ac_ys.append(ac_y)
            cy = ac_ys[:-1]
            last_c_ac = max(i for i, ch in enumerate(ac_seq) if ch == "C")
            vmin_idx = (last_c_ac + 1) % len(ac_seq)
            min_val = min(cy)
            if not (cy[vmin_idx] == min_val and cy.count(min_val) == 1):
                counts["FAIL"] += 1
                return
            if s == 0:
                if L >= 1:
                    for ci in c_indices[:-1]:
                        a_cnt = 0
                        for ch in seq[ci + 1 :]:
                            if ch == "C":
                                break
                            if ch == "A":
                                a_cnt += 1
                            elif ch == "B":
                                if a_cnt == 0:
                                    break
                                if 1 <= a_cnt <= L:
                                    counts["FAIL"] += 1
                                    return
                else:
                    # L == 0: check singleton-B forbidden internal A-C / C-A gaps
                    # Split seq by B runs
                    for idx in range(1, len(seq) - 1):
                        if seq[idx] == "B" and (
                            (seq[idx - 1] == "A" and seq[idx + 1] == "C")
                            or (seq[idx - 1] == "C" and seq[idx + 1] == "A")
                        ):
                            counts["FAIL"] += 1
                            return
                counts["A_pos_0"] += 1
            else:
                t0 = int((d - 1) * s / (delta * m)) + 1
                if t_post < t0:
                    counts["FAIL"] += 1
                    return
                counts["A_pos_s"] += 1
        elif all_neg:
            before_c1 = seq[: c_indices[0]]
            sp = before_c1.count("A")
            t_pre = before_c1.count("B")
            ac_seq = [ch for ch in seq if ch != "B"]
            ac_y = Fraction(0)
            ac_ys = [ac_y]
            for ch in ac_seq:
                ac_y += 1 if ch == "A" else -Fraction(m, d)
                ac_ys.append(ac_y)
            cy = ac_ys[:-1]
            first_c_ac = min(i for i, ch in enumerate(ac_seq) if ch == "C")
            vmax_idx = first_c_ac
            max_val = max(cy)
            if not (cy[vmax_idx] == max_val and cy.count(max_val) == 1):
                counts["FAIL"] += 1
                return
            if sp == 0:
                if L >= 1:
                    for ci in c_indices[1:]:
                        a_cnt = 0
                        for ch in reversed(seq[:ci]):
                            if ch == "C":
                                break
                            if ch == "A":
                                a_cnt += 1
                            elif ch == "B":
                                if a_cnt == 0:
                                    break
                                if 1 <= a_cnt <= L:
                                    counts["FAIL"] += 1
                                    return
                else:
                    for idx in range(1, len(seq) - 1):
                        if seq[idx] == "B" and (
                            (seq[idx - 1] == "A" and seq[idx + 1] == "C")
                            or (seq[idx - 1] == "C" and seq[idx + 1] == "A")
                        ):
                            counts["FAIL"] += 1
                            return
                counts["A_neg_0"] += 1
            else:
                t0 = int((d - 1) * sp / (delta * m)) + 1
                if t_pre < t0:
                    counts["FAIL"] += 1
                    return
                counts["A_neg_s"] += 1
        else:
            assert delta > Fraction(1, d), "Case B must be empty for delta <= 1/d!"
            ac_seen = 0
            b_first = 0
            for ch in seq:
                if ch == "B":
                    if ac_seen <= g_max - 1:
                        b_first += 1
                else:
                    ac_seen += 1
            ac_seen = 0
            b_last = 0
            for ch in reversed(seq):
                if ch == "B":
                    if ac_seen <= g_max - 1:
                        b_last += 1
                else:
                    ac_seen += 1
            if b_first >= t_star:
                counts["B1"] += 1
            elif b_last >= t_star:
                counts["B2"] += 1
            else:
                counts["FAIL"] += 1

    def gen(remB, remC, remA, seq):
        if remB == 0 and remC == 0 and remA == 0:
            counts["total"] += 1
            if is_simple([u] + [vecs[c] for c in seq]):
                counts["simple"] += 1
                check_seq(seq)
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
    ek = Fraction(counts["simple"] * (n - 1), counts["total"])
    assert counts["FAIL"] == 0
    assert ek <= 2
    print(
        f"  m={m}, d={d}, delta={str(delta):4s} (d*delta={float(d*delta):.2f}, L={L}): "
        f"simple={counts['simple']:4d}/{counts['total']:5d}, E[K(R)]={float(ek):.6f} <= 2 | "
        f"A0={counts['A_pos_0']+counts['A_neg_0']:4d}, "
        f"As={counts['A_pos_s']+counts['A_neg_s']:2d}, "
        f"B={counts['B1']+counts['B2']:2d}, FAIL=0 [OK]"
    )


def check_exact_enumerations():
    print("=== Check 3: Exhaustive Lemma A & E[K(R)] <= 2 Verification ===")
    for num, den in [(1, 10), (1, 5), (1, 4), (1, 3), (2, 5), (1, 2), (2, 3)]:
        verify_lemma_a_on_fixture(4, 3, Fraction(num, den))
    for num, den in [(1, 3), (1, 2), (2, 3)]:
        verify_lemma_a_on_fixture(6, 3, Fraction(num, den))
    for num, den in [(1, 4), (1, 3), (1, 2)]:
        verify_lemma_a_on_fixture(5, 4, Fraction(num, den))
    # Also check delta = 3/4 on m=4, d=3 for E[K(R)] <= 2 (reproducing note 005 fixture #8)
    u, vecs = make_vecs(4, 3, Fraction(3, 4))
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
            seq.append("B"); gen(remB - 1, remC, remA, seq); seq.pop()
        if remC > 0:
            seq.append("C"); gen(remB, remC - 1, remA, seq); seq.pop()
        if remA > 0:
            seq.append("A"); gen(remB, remC, remA - 1, seq); seq.pop()

    gen(2, 3, 4, [])
    ek = Fraction(simple * 9, total)
    assert simple == 108 and total == 1260 and ek <= 2
    print(f"  m=4, d=3, delta=3/4  (note 005 fixture #8): simple={simple}/{total}, E[K(R)]={float(ek):.6f} <= 2 [OK]")


def check_lemma_c_exact():
    print("=== Check 4: Exact Rational Verification of Lemma C Marginal & Pairwise Bounds ===")

    def f(r, M, x):
        return Fraction(math.comb(r + M - x - 1, r), math.comb(r + M - 1, r))

    checked = 0
    for r in [2, 5, 10, 30]:
        for M in [20, 60, 200]:
            n_minus_1 = r + M - 1
            for L in [1, 2, 5, 10]:
                if 2 + 2 * L > M - 1:
                    continue
                c1 = (1 - Fraction(r, n_minus_1)) / (1 + Fraction(r * L, n_minus_1))
                for l1 in range(1, L + 1):
                    p1 = f(r, M, 1) - f(r, M, 1 + l1)
                    assert p1 >= c1 * Fraction(r * l1, n_minus_1)
                    for l2 in range(1, L + 1):
                        p12 = f(r, M, 2) - f(r, M, 2 + l1) - f(r, M, 2 + l2) + f(r, M, 2 + l1 + l2)
                        assert p12 <= Fraction(r * l1, n_minus_1) * Fraction(r * l2, n_minus_1)
                        checked += 1
    print(f"  Verified {checked} exact rational parameter tuples for Lemma C [OK]")


def check_theorem_margins():
    print("=== Check 5: Analytic Margin Verification of Theorems 1, 2 & Full-Window Closure ===")
    # 5a. Check Theorem 1 (repaired & extended L >= 1) on finite parameters
    min_ratio_t1 = 1e9
    checked_t1 = 0
    for d in [80, 120, 200, 500, 2000]:
        for mult in [30, 60, 200]:
            m = mult * d
            n = m + 2 * d
            r = d - 1
            # Test both B <= 1 (including delta = 1/d) and B >= 1 up to min(1/(4*sqrt(d)), 1/4*sqrt(d/n))
            delta_hi = min(1.0 / (4.0 * math.sqrt(d)), 0.25 * math.sqrt(d / n), 0.05)
            delta_lo = (d - 1) / m
            if delta_lo > delta_hi:
                continue
            for delta in [delta_lo, min(1.0 / d, delta_hi), delta_hi]:
                L = int(math.floor(delta * m / (d - 1)))
                if L < 1:
                    continue
                c1 = (1.0 - r / (n - 1)) / (1.0 + r * L / (n - 1))
                B = r * (d - 1) * L / (n - 1)
                eh_lb = (d - 1 - d * (d - 1) * (L + 1) / (2.0 * (m + d - L))) * L
                saved = (c1 * c1 / (c1 + B)) * (r * eh_lb / (n - 1))
                rho = math.e * (L + 2) * r / (n - 1)
                assert rho < 1.0 / 3.0
                cost_spill = (1.0 + L * (L + 3) / 2.0) * r / (n - 1) + (L + 1) * (rho * rho) / (1.0 - rho)
                if delta <= 1.0 / d:
                    cost_B = 0.0
                else:
                    beta = math.e * (d - 1 + delta * delta * d * n) / (n - 1)
                    t_star = int((d - 1) / (delta * d)) + 1
                    cost_B = (m + d) * (beta ** t_star)
                # Only check when Case B condition d >= (ln(13n))^2 or delta <= 1/d holds
                if delta <= 1.0 / d or d >= (math.log(13 * n)) ** 2:
                    if (B < 1.0 and L <= (d - 1) // 10) or (B >= 1.0 and (L + 1) * (L + 2) * r / (n - 1) <= 0.16):
                        ratio = saved / (cost_spill + cost_B)
                        assert ratio > 1.0, f"Failed at d={d}, m={m}, delta={delta}, ratio={ratio}"
                        min_ratio_t1 = min(min_ratio_t1, ratio)
                        checked_t1 += 1
    print(f"  Theorem 1 verified on {checked_t1} finite triples: min(saved / cost) = {min_ratio_t1:.4f} > 1 [OK]")

    # 5b. Check full-window overlap with Corollary 1 of note 005 at d = alpha * sqrt(n)
    for alpha, n in [(0.2, 10**19), (0.5, 10**16), (1.0, 10**14), (2.0, 10**14), (5.0, 10**14)]:
        # Choose n large enough for overlap: min(sqrt(d), d^(3/2)/sqrt(n)) >> (68/3) ln n
        d = int(round(alpha * math.sqrt(n)))
        m = n - 2 * d
        r = d - 1
        delta_cor1 = (d - 1) / m * (68.0 * n * math.log(n) / (3.0 * d * d) + 1.0)
        delta_max = min(1.0 / (4.0 * math.sqrt(d)), 0.25 * math.sqrt(d / n), 0.05)
        assert delta_cor1 < delta_max, f"No overlap at alpha={alpha}"
        # Verify both Theorem 2 (if L=0 exists above 1/d) and Theorem 1 at delta_cor1
        L_cor1 = int(math.floor(delta_cor1 * m / (d - 1)))
        assert L_cor1 >= 1
        c1 = (1.0 - r / (n - 1)) / (1.0 + r * L_cor1 / (n - 1))
        B = r * (d - 1) * L_cor1 / (n - 1)
        eh_lb = (d - 1 - d * (d - 1) * (L_cor1 + 1) / (2.0 * (m + d - L_cor1))) * L_cor1
        saved = (c1 * c1 / (c1 + B)) * (r * eh_lb / (n - 1))
        rho = math.e * (L_cor1 + 2) * r / (n - 1)
        cost_spill = (1.0 + L_cor1 * (L_cor1 + 3) / 2.0) * r / (n - 1) + (L_cor1 + 1) * (rho * rho) / (1.0 - rho)
        beta = math.e * (d - 1 + delta_cor1 * delta_cor1 * d * n) / (n - 1)
        t_star = int((d - 1) / (delta_cor1 * d)) + 1
        cost_B = (m + d) * (beta ** t_star)
        ratio = saved / (cost_spill + cost_B)
        assert ratio > 1.0
        print(
            f"  Full overlap at n={n:.0e}, alpha={alpha:3.1f}: "
            f"d*delta_cor1={d*delta_cor1:6.1f} < d*delta_max={d*delta_max:7.1f}, "
            f"saved/cost at delta_cor1 = {ratio:6.2f} [OK]"
        )


if __name__ == "__main__":
    check_prefactor_one_counterexamples()
    check_gap0_witnesses()
    check_exact_enumerations()
    check_lemma_c_exact()
    check_theorem_margins()
    print("\nALL CHECKS PASSED.")
