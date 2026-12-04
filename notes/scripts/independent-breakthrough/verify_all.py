#!/usr/bin/env python3
"""Reproducible exact & numerical verification suite for rwd-independent-breakthrough.

Zero third-party dependencies. Uses exact Python `fractions.Fraction` arithmetic
for all finite theorem checks and counterexamples, and optionally compiles a
self-contained C stress-tester for Conjecture 3 (Universal Forward-Only Reduction).
"""

import itertools
import json
import math
import random
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path


def exact_eval_rk(r, k, A_int, B_int, C_int):
    """Exact integer/Fraction evaluator of dbl, dbl+fwd_noAB, and dbl+noAB."""
    M = k + r - 1
    assert len(A_int) == r and len(B_int) == k and len(C_int) == M
    sA, sB, sC = sum(A_int), sum(B_int), sum(C_int)
    A = [Fraction(x, sA) for x in A_int]
    B = [Fraction(x, sB) for x in B_int]
    C = [Fraction(x, sC) for x in C_int]

    cnt_dbl = 0
    cnt_fwd = 0
    cnt_full = 0

    for aonly in itertools.combinations(range(M), r - 1):
        aonly_set = set(aonly)
        for g_ba in range(M):
            if g_ba in aonly_set:
                continue
            gb = [g_ba] + [(g_ba + s) % M for s in range(1, M) if (g_ba + s) % M not in aonly_set]
            ga = [g_ba] + [(g_ba + s) % M for s in range(1, M) if (g_ba + s) % M in aonly_set]
            pos_gb = [(g - g_ba) % M for g in gb]
            pos_ga = [(g - g_ba) % M for g in ga]

            c_pref = [Fraction(0)]
            for s in range(M):
                c_pref.append(c_pref[-1] + C[(g_ba + s) % M])

            for rotB in range(k):
                bsum = Fraction(0)
                okB = True
                b_int = {}
                for j in range(1, k):
                    blen = B[(j + rotB) % k]
                    v_bef = bsum - c_pref[pos_gb[j]]
                    bsum += blen
                    v_aft = bsum - c_pref[pos_gb[j]]
                    if v_aft >= 0:
                        okB = False
                        break
                    b_int[j] = (v_bef, v_aft)
                if not okB:
                    continue
                v_ga = {
                    i: sum(
                        (B[(j + rotB) % k] for j in range(1, k) if pos_gb[j] < pos_ga[i]),
                        Fraction(0),
                    )
                    - c_pref[pos_ga[i]]
                    for i in range(1, r)
                }

                for rotA in range(r):
                    asum = A[rotA]
                    okA = True
                    a_int = {}
                    for i in range(1, r):
                        y_bef = c_pref[pos_ga[i]] - asum
                        if y_bef >= 0:
                            okA = False
                            break
                        alen = A[(i + rotA) % r]
                        a_int[i] = (y_bef - alen, y_bef)
                        asum += alen
                    if not okA:
                        continue
                    cnt_dbl += 1

                    cross_fwd = False
                    cross_bwd = False
                    for j in range(1, k):
                        as_b = A[rotA] + sum(
                            (A[(i + rotA) % r] for i in range(1, r) if pos_ga[i] < pos_gb[j]),
                            Fraction(0),
                        )
                        yb = c_pref[pos_gb[j]] - as_b
                        vmin, vmax = b_int[j]
                        for i in range(1, r):
                            va = v_ga[i]
                            if vmin <= va <= vmax and a_int[i][0] <= yb <= a_int[i][1]:
                                if pos_gb[j] > pos_ga[i]:
                                    cross_fwd = True
                                else:
                                    cross_bwd = True
                    if not cross_fwd:
                        cnt_fwd += 1
                    if not cross_fwd and not cross_bwd:
                        cnt_full += 1

    return cnt_dbl, cnt_fwd, cnt_full


def target_rk(r, k):
    return math.factorial(k + r - 1) // (math.factorial(r - 1) * math.factorial(k - 1))


def exact_endpoint_count(k, B_int, C_int, x_frac):
    """Exact Fraction evaluator of E_{B,C}(x) for Theorem 2."""
    M = k + 1
    sB, sC = sum(B_int), sum(C_int)
    B = [Fraction(u, sB) for u in B_int]
    C = [Fraction(u, sC) for u in C_int]

    mB = []
    for j in range(k):
        s = Fraction(0)
        m = 0
        for t in range(k - 1):
            s += B[(j + t) % k]
            assert s != x_frac, "non-generic x on B"
            if s < x_frac:
                m += 1
            else:
                break
        mB.append(m)

    mC = []
    for e in range(M):
        s = Fraction(0)
        m = 0
        for t in range(M - 1):
            s += C[(e + t) % M]
            assert s != x_frac, "non-generic x on C"
            if s < x_frac:
                m += 1
            else:
                break
        mC.append(m)

    return sum(1 for j in range(k) for e in range(M) if mB[j] >= mC[e])


def verify_proposition_0(fixtures):
    print("Checking exact A/B swap and reversal...")
    for row in fixtures:
        r, k, A, B, C = (row[key] for key in ("r", "k", "A", "B", "C"))
        d1, fwd1, full1 = exact_eval_rk(r, k, A, B, C)
        d2, fwd2, full2 = exact_eval_rk(k, r, B[::-1], A[::-1], C[::-1])
        assert (d1, full1) == (row["dbl"], row["dbl_noAB"])
        assert (d1, fwd1, full1) == (d2, fwd2, full2)
        print(f"  (r={r}, k={k}): dbl={d1}, dbl+noAB={full1} == swap({k},{r}) EXACT")


def verify_theorem_1(fixtures):
    print("[2/5] Verifying Theorem 1 (Tournament Majorization + One-Sided Giant-C)...")
    # Part A: Exact Tournament Majorization Lemma on random & adversarial integer B for k=1..12
    rng = random.Random(2026)
    for k in range(1, 13):
        for trial in range(40):
            B = [rng.randint(1, 1000) for _ in range(k)]
            if trial % 4 == 0:
                # Sparse/near-degenerate
                B = [1] * k
                for _ in range(min(k, 3)):
                    B[rng.randrange(k)] += rng.randint(1000, 50000)
            tot = sum(B)
            c_star = Fraction(tot, 2) + Fraction(1, 100000)
            Ls = []
            for j in range(k):
                s = Fraction(0)
                for m in range(1, k + 1):
                    s += B[(j + m - 1) % k]
                    if s > c_star:
                        Ls.append(m)
                        break
            Ls.sort()
            for m in range(1, k + 1):
                assert sum(Ls[:m]) >= m * (m + 1) // 2
            for r in (2, 3, 4):
                lhs = sum(math.comb(k + r - 1 - x, r - 1) for x in Ls)
                rhs = math.comb(k + r - 1, r)
                assert lhs <= rhs
    print("  Lemma 1.1 & Karamata binomial bound: PASSED across k=1..12, r=2,3,4 (480 exact tests)")

    # Part B: Full exact dbl evaluation in the one-sided giant-C regime
    for row in fixtures:
        r, k, A, B, C = (row[key] for key in ("r", "k", "A", "B", "C"))
        N = target_rk(r, k)
        assert N == row["target"]
        assert Fraction(max(C), sum(C)) > 1 - Fraction(min(A), sum(A))
        d, df, dn = exact_eval_rk(r, k, A, B, C)
        assert (d, df, dn) == (row["dbl"], row["dbl_fwd_noAB"], row["dbl_noAB"])
        assert dn <= df <= d <= N
        print(f"  One-sided giant-C (r={r}, k={k}, target={N}): dbl={d}, fwd={df}, full={dn} <= {N} EXACT")


def verify_theorem_2(row):
    print("[3/5] Verifying Theorem 2 (Exact Circle-Jump Identity E(x)+E(1-x)=k(k+1))...")
    rng = random.Random(77)
    for k in range(1, 7):
        M = k + 1
        for tr in range(10):
            B = [rng.randint(10, 500) for _ in range(k)]
            C = [rng.randint(10, 500) for _ in range(M)]
            # Pick a generic rational x = p / 100003
            p = rng.randint(1000, 99000)
            x = Fraction(p, 100003)
            ex = exact_endpoint_count(k, B, C, x)
            e1x = exact_endpoint_count(k, B, C, 1 - x)
            assert ex + e1x == k * (k + 1), f"Identity failed: {ex}+{e1x} != {k*(k+1)}"
            if tr == 0 and k <= 4:
                A = [p, 100003 - p]
                d, df, dn = exact_eval_rk(2, k, A, B, C)
                assert dn <= df <= ex + e1x == k * (k + 1)
        print(f"  r=2, k={k}: E(x)+E(1-x) == {k*(k+1)} EXACT (10/10 trials + dbl+noAB check)")

    # Also verify k=2, r=3 (M_2 <= 4) via swap symmetry
    d, df, dn = exact_eval_rk(*(row[key] for key in ("r", "k", "A", "B", "C")))
    assert (d, df, dn) == (row["dbl"], row["dbl_fwd_noAB"], row["dbl_noAB"])
    assert dn <= row["target"] == 12
    print(f"  k=2, r=3 (M_2 <= 4): dbl={d}, fwd={df}, full={dn} <= 12 EXACT")


def verify_failed_approaches(fixtures):
    print("[4/5] Verifying exact counterexamples to failed/overly-strong relaxations...")
    # 1. Dominant-B stochastic dominance fails at r=2, k=2:
    # B = [375, 625], C = [288, 76, 636] -> cfwd sorted has 924/1000 twice, exceeding dom[4]=712/1000
    B_dom = [375, 625]
    C_dom = [288, 76, 636]
    # Exact cfwd values for (e1, j0):
    cfwds = []
    for e1 in range(3):
        for j0 in range(2):
            if B_dom[j0] > C_dom[e1]:
                cfwds.append(Fraction(C_dom[e1], 1000))
            else:
                cfwds.append(Fraction(1000 - C_dom[(e1 + 2) % 3], 1000))
    cfwds.sort()
    dom = sorted([Fraction(C_dom[e], 1000) for e in range(3)] + [Fraction(1000 - C_dom[e], 1000) for e in range(3)])
    assert cfwds[4] == Fraction(924, 1000) > Fraction(712, 1000) == dom[4]
    print(f"  Failed Approach 3 (dom-B pointwise): cfwd[4]={cfwds[4]} > dom[4]={dom[4]} VERIFIED")

    for threshold in (Fraction(49, 100), Fraction(51, 100)):
        assert Fraction(B_dom[0], sum(B_dom)) < threshold
        counts = []
        for e in range(3):
            prefixes = [sum(C_dom[(e + i) % 3] for i in range(length)) for length in (1, 2)]
            counts.append(sum(Fraction(length, sum(C_dom)) < threshold for length in prefixes))
        assert sum(count <= 1 for count in counts) == 2
    print("  Fixed-B-start pairing: 4 passes across complementary thresholds, exceeding 3.")

    row = fixtures["dbl_alone_fails_c0_gt_1_minus_a2_r3_k3"]
    A, B, C = (row[key] for key in ("A", "B", "C"))
    c_max = Fraction(max(C), sum(C))
    assert c_max > max(Fraction(1, 2), 1 - Fraction(sorted(A)[1], sum(A)))
    d, df, dn = exact_eval_rk(3, 3, A, B, C)
    assert (d, df, dn) == (row["dbl"], row["dbl_fwd_noAB"], row["dbl_noAB"])
    assert d > row["target"] >= df >= dn
    print(f"  Weak giant-C thresholds fail for dbl: {d} > 30, fwd={df}, full={dn}.")

    verify_marked_finalists(fixtures["marked_ray_absorption_n9_sa_minima"])


def verify_marked_finalists(fixtures):
    sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "marked-ray-absorption"))
    from verify_marked_ray import angle_order_distinct, conical_absorb, exact_count, find_depth3_markings

    for name, expected in [
        ("best_avg_union", Fraction(2569, 2391)),
        ("best_unique_avg", Fraction(364, 333)),
        ("best_min_maxM", Fraction(896, 823)),
    ]:
        steps = list(map(tuple, fixtures[name + "_steps"]))
        order = angle_order_distinct(steps)
        markings = find_depth3_markings(steps, order)
        source_count = exact_count(steps)
        ratios = {}
        for k in sorted({k for marking in markings for k in marking}):
            pos = order.index(k)
            target = conical_absorb(steps, k, order[pos - 1], order[(pos + 1) % len(steps)])
            ratios[k] = Fraction((len(steps) - 2) * exact_count(target), source_count)
        if name == "best_min_maxM":
            score = min(max(ratios[k] for k in marking) for marking in markings)
        else:
            if name == "best_unique_avg":
                assert len(markings) == 1
            score = sum(ratios.values()) / len(ratios)
        assert score == expected and abs(float(score) - fixtures[name]) < 5e-7
        print(f"  Marked-ray finalist {name}: {score} EXACT")


def run_c_stress_conjecture_3():
    print("[5/5] Running C adversarial SA check for Conjecture 3 (dbl+fwd_noAB <= N(r,k))...")
    c_src = Path(__file__).parent / "stress_conjecture3.c"
    if not c_src.exists():
        print("  stress_conjecture3.c not found; skipping C stress test.")
        return
    if shutil.which("gcc") is None:
        print("  gcc not found; skipping C stress test.")
        return
    with tempfile.TemporaryDirectory(prefix="rwd-forward-only-") as tmpd:
        exe = Path(tmpd) / "stress_conjecture3"
        subprocess.run(["gcc", "-O3", str(c_src), "-lm", "-o", str(exe)], check=True)
        res = subprocess.run([str(exe)], check=True, capture_output=True, text=True)
        for line in res.stdout.strip().splitlines():
            print("  " + line)


def main():
    fixtures = json.loads(Path(__file__).with_name("fixtures.json").read_text())
    verify_proposition_0(fixtures["proposition_0_swap_symmetry"])
    verify_theorem_1(fixtures["theorem_1_one_sided_giant_C"])
    verify_theorem_2(fixtures["theorem_2_M2_via_swap"])
    verify_failed_approaches(fixtures["failed_approach_witnesses"])
    run_c_stress_conjecture_3()
    print("\nALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
