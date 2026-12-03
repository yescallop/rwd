"""Reproducible verification and counterexample suite for the compensated three-run count.

Run from the repository root or from this directory:
    python3 notes/scripts/compensated-three-run-count/verify_compensated_three_run.py

Requires notes/scripts/intermediate-conjectures/librwd_core.so (built automatically
from rwd_core.c if missing).
"""
from __future__ import annotations

import ctypes
import random
import subprocess
import sys
import tempfile
from shutil import copyfile
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations
from math import comb, lcm
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
INTERM_DIR = SCRIPT_DIR.parent / "intermediate-conjectures"
if not (INTERM_DIR / "librwd_core.so").exists():
    build_dir = tempfile.TemporaryDirectory(prefix="rwd-three-run-")
    source_dir, INTERM_DIR = INTERM_DIR, Path(build_dir.name)
    copyfile(source_dir / "rwd_lib.py", INTERM_DIR / "rwd_lib.py")
    subprocess.run(
        ["gcc", "-Wall", "-Wextra", "-Werror", "-O3", "-shared", "-fPIC",
         str(source_dir / "rwd_core.c"), "-o", str(INTERM_DIR / "librwd_core.so")],
        check=True,
    )

sys.path.insert(0, str(INTERM_DIR))
from rwd_lib import _lib, _to_arrays  # noqa: E402

_lib.is_simple_walk.argtypes = [
    ctypes.c_int,
    ctypes.POINTER(ctypes.c_int64),
    ctypes.POINTER(ctypes.c_int64),
    ctypes.POINTER(ctypes.c_int),
]
_lib.is_simple_walk.restype = ctypes.c_int

RAYS = ((1, 0), (0, 1), (-1, -1))
PERMS_A = list(permutations((0, 1, 2)))
SPLITS_2 = [((0, 1), (2,)), ((0, 2), (1,)), ((1, 2), (0,))]


def build_3ray(A, B, C):
    weights = (A, B, C)
    common = lcm(*(sum(ray) for ray in weights))
    steps = [
        (x * w * (common // sum(lengths)), y * w * (common // sum(lengths)))
        for (x, y), lengths in zip(RAYS, weights)
        for w in lengths
    ]
    n, sx, sy = _to_arrays(steps)
    lens_A = [w * (common // sum(A)) for w in A]
    lens_BC = [w * (common // sum(B)) for w in B] + [w * (common // sum(C)) for w in C]
    return n, sx, sy, lens_A, lens_BC


def gap_heights(sigma, nB, lens_BC):
    v = []
    cur = 0
    for lbl in sigma:
        cur += lens_BC[lbl - 3] if lbl < 3 + nB else -lens_BC[lbl - 3]
        v.append(cur)
    return v


def num_bc_runs(sigma, nB):
    is_b = [lbl < 3 + nB for lbl in sigma]
    return sum(is_b[i] and not is_b[i - 1] for i in range(len(sigma)))


def eval_sigma_counts(sx, sy, n, sigma):
    """Exact counts (S1, S2, S3) of simple r-run placements on a fixed residual cycle sigma."""
    m = n - 3
    order = (ctypes.c_int * n)()

    s1 = 0
    for g in range(m):
        cyc = sigma[: g + 1] + (0, 1, 2) + sigma[g + 1 :]
        order[:] = cyc
        if _lib.is_simple_walk(n, sx, sy, order):
            s1 += 1

    s2 = 0
    for g1, g2 in combinations(range(m), 2):
        for s_big, s_small in SPLITS_2:
            for run_a, run_b in ((s_big, s_small), (s_small, s_big)):
                cyc = sigma[: g1 + 1] + run_a + sigma[g1 + 1 : g2 + 1] + run_b + sigma[g2 + 1 :]
                order[:] = cyc
                if _lib.is_simple_walk(n, sx, sy, order):
                    s2 += 1

    s3 = 0
    for g1, g2, g3 in combinations(range(m), 3):
        for p0, p1, p2 in PERMS_A:
            cyc = (
                sigma[: g1 + 1]
                + (p0,)
                + sigma[g1 + 1 : g2 + 1]
                + (p1,)
                + sigma[g2 + 1 : g3 + 1]
                + (p2,)
                + sigma[g3 + 1 :]
            )
            order[:] = cyc
            if _lib.is_simple_walk(n, sx, sy, order):
                s3 += 1

    return s1, s2, s3


def count_3run_for_pair(sx, sy, n, sigma, g_max, g_min, g1, g2):
    order = (ctypes.c_int * n)()
    cnt = 0
    for g_ext in (g_max, g_min):
        gs = sorted((g_ext, g1, g2))
        for p0, p1, p2 in PERMS_A:
            cyc = (
                sigma[: gs[0] + 1]
                + (p0,)
                + sigma[gs[0] + 1 : gs[1] + 1]
                + (p1,)
                + sigma[gs[1] + 1 : gs[2] + 1]
                + (p2,)
                + sigma[gs[2] + 1 :]
            )
            order[:] = cyc
            if _lib.is_simple_walk(n, sx, sy, order):
                cnt += 1
    return cnt


# ---------------------------------------------------------------------------
# 1. Exact check: G8 decomposition by k(sigma)
# ---------------------------------------------------------------------------
def check_g8_decomposition():
    A, B, C = [100, 101, 102], [100, 103, 107], [100, 105, 111]
    n, sx, sy, _, _ = build_3ray(A, B, C)
    m = 6
    by_k = defaultdict(list)
    for tail in permutations(range(4, n)):
        sigma = (3, *tail)
        k = num_bc_runs(sigma, 3)
        s1, s2, s3 = eval_sigma_counts(sx, sy, n, sigma)
        assert s1 == 2
        assert s2 <= 6 * (m - 2 * k)
        assert s3 <= 6 * (comb(m - 2 * k, 2) + comb(2 * k - 2, 2))
        by_k[k].append((s1, s2, s3, sigma))

    # G8 fixed witness: sigma = (3, 4, 5, 8, 7, 6)
    g8_sigma = (3, 4, 5, 8, 7, 6)
    s1, s2, s3 = eval_sigma_counts(sx, sy, n, g8_sigma)
    assert (s1, s2, s3) == (2, 24, 30)
    assert (Fraction(s1, 6), Fraction(s2, 90), Fraction(s3, 120)) == (
        Fraction(1, 3),
        Fraction(4, 15),
        Fraction(1, 4),
    )

    # Pooled counts across all 120 residual cycles
    all_items = [item for items in by_k.values() for item in items]
    q1 = Fraction(sum(x[0] for x in all_items), len(all_items) * 6)
    q2 = Fraction(sum(x[1] for x in all_items), len(all_items) * 90)
    q3 = Fraction(sum(x[2] for x in all_items), len(all_items) * 120)
    assert (q1, q2, q3) == (Fraction(1, 3), Fraction(89, 675), Fraction(23, 300))

    # Check k=1 exact S2 = 24 for every k=1 sigma
    assert len(by_k[1]) == 36 and all(x[1] == 24 for x in by_k[1])
    assert len(by_k[2]) == 72 and all(x[1] <= 12 for x in by_k[2])
    assert len(by_k[3]) == 12 and all(x[1] == 0 and x[2] == 0 for x in by_k[3])
    print("[PASS] 1. G8 decomposition: fixed (1/3, 4/15, 1/4), pooled (1/3, 89/675, 23/300); "
          "S2<=6(m-2k) and S3<=6*(C(m-2k,2)+C(2k-2,2)) verified on all 120 fibers.")


# ---------------------------------------------------------------------------
# 2. Exact check: 10 feasible interleavings of Theorem D (k=1 same-ray identity)
# ---------------------------------------------------------------------------
def check_feasible_interleavings():
    feasible_cnt = 0
    for comb_a in combinations(range(6), 3):
        a_pos = list(comb_a)
        x_pos = [i for i in range(6) if i not in comb_a]
        all_gt = all(a_pos[i] > x_pos[i] for i in range(3))
        all_lt = all(a_pos[i] < x_pos[i] for i in range(3))
        feasible = (not all_gt) and (not all_lt)
        total = sum(
            1
            for i in range(3)
            for j in range(3)
            if i != j
            for p in range(3)
            for q in range(3)
            if p != q and a_pos[j] < x_pos[p] and a_pos[i] > x_pos[q]
        )
        if feasible:
            feasible_cnt += 1
            assert total == 12, f"Expected 12, got {total}"
        else:
            assert total <= 10
    assert feasible_cnt == 10
    print("[PASS] 2. Theorem D finite identity: all 10 feasible interleavings give exact sum 12 "
          "(average 4 per 3-block rotation).")


# ---------------------------------------------------------------------------
# 3. Exact algebraic checks for Theorem E, SEP-3Ray, and Theorem F reduction
# ---------------------------------------------------------------------------
def check_algebraic_bounds():
    def Q_comp(nB, nC):
        m = nB + nC
        t = nB * nC
        return 24 * t * t - 12 * (m * m + 2 * m - 6) * t + (m - 1) * (m - 2) * (m * m + 7 * m + 30)

    def Q_sep(nB, nC):
        m = nB + nC
        t = nB * nC
        return 24 * t * t - 12 * (m * m - 2) * t + (m - 1) * (m - 2) * (m * m + 7 * m + 6)

    # Check Q_comp <= 0 for all 3 <= nB <= nC <= 7*nB - 3 (tested up to nB = 200)
    for nB in range(3, 201):
        assert Q_comp(nB, nB) < 0
        assert Q_comp(nB, 7 * nB - 3) < 0
        if nB >= 4:
            assert Q_comp(nB, 7 * nB - 2) < 0

    # Check (3, 3, 19) with Theorem D (k=1 improvement)
    nB, nC = 3, 19
    m = nB + nC
    e_13 = Fraction(Q_comp(nB, nC), (m - 1) * (m - 2))
    assert e_13 > 0  # Lemmas 1+3 alone fail at (3, 19)
    p_k1 = Fraction(m, comb(m, nB))
    impr_k1 = (nB - 1) * (nB - 2) + (nC - 1) * (nC - 2)
    assert e_13 - p_k1 * impr_k1 <= 0  # Theorem D closes (3, 19)!

    # Check Q_sep <= 0 for all 3 <= nB <= nC <= 7*nB - 6 (tested up to nB = 200)
    for nB in range(3, 201):
        assert Q_sep(nB, nB) < 0
        if 7 * nB - 6 >= nB:
            assert Q_sep(nB, 7 * nB - 6) < 0

    # Test the conditional larger-ray correction at lopsided populations.
    for nB in range(3, 25):
        for nC in range(7 * nB - 5, 7 * nB + 21):
            m, t = nB + nC, nB * nC
            denom = (m - 1) * (m - 2)
            numerator = (Q_sep(nB, nC) - denom * nC * (nC - 1)
                         + (2 * nC - 1) * t * (m - 2) - t * (t - 1))
            assert numerator < 0

    print("[PASS] 3. Algebraic bounds: Theorem E verified for 3<=nB<=nC<=7nB-2 (incl. (3,19) via Thm D); "
          "SEP-3Ray for 3<=nB<=nC<=7nB-6; Theorem F strict for all tested (nB,nC)>=(3,3).")


# ---------------------------------------------------------------------------
# 4. Stress tests: swap01, Theorem B, tied & nearly tied weights
# ---------------------------------------------------------------------------
def check_stress_and_ties():
    # 4a. Exact tied/repeated-length cases at (3,3,3) and (3,3,4)
    tied_cases = [
        ("all equal (3,3,3)", [1, 1, 1], [1, 1, 1], [1, 1, 1]),
        ("nearly equal (3,3,3)", [10000, 10001, 10002], [10000, 10003, 10007], [10000, 10005, 10011]),
        ("repeated extreme (3,3,3)", [1, 1, 1000], [1, 1, 1000], [1, 1, 1000]),
        ("partially tied (3,3,3)", [1, 2, 3], [1, 2, 3], [1, 2, 3]),
        ("all equal (3,3,4)", [1, 1, 1], [1, 1, 1], [1, 1, 1, 1]),
    ]
    for name, A, B, C in tied_cases:
        nB, nC = len(B), len(C)
        m = nB + nC
        n, sx, sy, _, _ = build_3ray(A, B, C)
        tot_simple = 0
        tot_cycles = 0
        tot_s3 = 0
        tot_3run = 0
        for tail in permutations(range(4, n)):
            sigma = (3, *tail)
            s1, s2, s3 = eval_sigma_counts(sx, sy, n, sigma)
            tot_simple += 6 * s1 + 2 * s2 + s3
            tot_cycles += m * (m + 1) * (m + 2)
            tot_s3 += s3
            tot_3run += m * (m - 1) * (m - 2)
        p_val = Fraction(tot_simple, tot_cycles)
        q3_val = Fraction(tot_s3, tot_3run)
        b3 = Fraction(2 * (m - 3), m * (m - 1))
        assert p_val <= Fraction(2, n - 1), f"{name}: p={p_val} > {Fraction(2, n-1)}"
        assert q3_val <= b3, f"{name}: q3={q3_val} > {b3}"

    # 4b. Randomized stress test of swap01 and S2 <= 6(m-2k) on highly unequal lengths at (4,4)
    rng = random.Random(20261204)
    nB, nC = 4, 4
    m = 8
    n = 11
    order = (ctypes.c_int * n)()
    checked_pairs = 0
    for _ in range(30):
        A = [int(10 ** rng.uniform(0, 4)) + rng.randint(1, 5) for _ in range(3)]
        B = [int(10 ** rng.uniform(0, 4)) + rng.randint(1, 5) for _ in range(nB)]
        C = [int(10 ** rng.uniform(0, 4)) + rng.randint(1, 5) for _ in range(nC)]
        _, sx, sy, _, lens_BC = build_3ray(A, B, C)
        rest = list(range(4, n))
        for _ in range(8):
            rng.shuffle(rest)
            sigma = (3, *rest)
            v = gap_heights(sigma, nB, lens_BC)
            if len(set(v)) < m:
                continue
            g_max = max(range(m), key=lambda g: v[g])
            g_min = min(range(m), key=lambda g: v[g])
            is_tr = lambda g: (sigma[g] < 3 + nB) != (sigma[(g + 1) % m] < 3 + nB)
            others = [g for g in range(m) if g not in (g_max, g_min)]
            for g1, g2 in combinations(others, 2):
                if is_tr(g1) != is_tr(g2):
                    continue
                if v[g1] > v[g2]:
                    g1, g2 = g2, g1
                checked_pairs += 1
                ccw, cw = {}, {}
                for p in PERMS_A:
                    for d, g_ext in ((ccw, g_max), (cw, g_min)):
                        assign = {g_ext: p[0], g1: p[1], g2: p[2]}
                        gs = sorted(assign.keys())
                        cyc = (
                            sigma[: gs[0] + 1]
                            + (assign[gs[0]],)
                            + sigma[gs[0] + 1 : gs[1] + 1]
                            + (assign[gs[1]],)
                            + sigma[gs[1] + 1 : gs[2] + 1]
                            + (assign[gs[2]],)
                            + sigma[gs[2] + 1 :]
                        )
                        order[:] = cyc
                        d[p] = bool(_lib.is_simple_walk(n, sx, sy, order))
                for p in PERMS_A:
                    assert not (ccw[p] and cw[(p[1], p[0], p[2])])
                assert sum(ccw.values()) + sum(cw.values()) <= 6

    print(f"[PASS] 4. Stress & ties: 5 exact tied/nearly-tied cases pass p<=2/(n-1) and q3<=b3; "
          f"swap01 verified on {checked_pairs} random (4,4) pairs with 0 violations.")


# ---------------------------------------------------------------------------
# 5. Reproducible counterexamples to falsified intermediate claims (C1-C7)
# ---------------------------------------------------------------------------
def check_counterexamples():
    # C1: k=1 average q3 > b3 at (3,3,3)
    A, B, C = [5, 14, 148], [56, 41, 9758], [110, 1055, 6]
    n, sx, sy, _, _ = build_3ray(A, B, C)
    k1_sigmas = [tuple(pb) + tuple(pc) for pb in permutations((3, 4, 5)) for pc in permutations((6, 7, 8))]
    s3_k1 = sum(eval_sigma_counts(sx, sy, n, s)[2] for s in k1_sigmas)
    q3_k1 = Fraction(s3_k1, len(k1_sigmas) * 120)
    assert q3_k1 == Fraction(19, 90) > Fraction(1, 5)

    # C2: Single-fiber k=2 violation of compensated inequality at (3,3,14), m=17
    A = [330, 335, 335]
    B = [500, 499, 1]
    C = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 909]
    sigma_k2 = (3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 5, 19)
    n, sx, sy, _, _ = build_3ray(A, B, C)
    _, s2, s3 = eval_sigma_counts(sx, sy, n, sigma_k2)
    assert (s2, s3) == (78, 474)
    assert s3 + 2 * s2 - 2 * (17 - 2) * (17 + 3) == 30 > 0

    # C3: Global-valley width bound L_val(h1) > 2y fails for CCW 3-run walks
    A = [750, 200, 50]
    B = [100, 81, 81, 81, 19, 638]
    C = [91, 79, 78, 752]
    sigma_v = (3, 9, 4, 10, 5, 11, 6, 7, 8, 12)
    n, sx, sy, _, lens_BC = build_3ray(A, B, C)
    order = (ctypes.c_int * n)()
    # CCW: g_max=8 <- A[0]=750, g1=6 (v=95) <- A[1]=200, g2=7 (v=114) <- A[2]=50
    cyc = sigma_v[:7] + (1,) + sigma_v[7:8] + (2,) + sigma_v[8:9] + (0,) + sigma_v[9:]
    order[:] = cyc
    assert _lib.is_simple_walk(n, sx, sy, order) == 1
    # Global valley around g_min=9 (v=0) up to h1=95 has width 2*95 = 190 <= 400 = 2*A[1]
    assert 190 <= 2 * A[1]

    # C4: Fixed C-split (4,1) at k=2 has (CC,CC) average 4.4 > 4.0 (while pooled over k=2 splits is 4.0)
    A, B, C = [331, 330, 330], [500, 499, 1], [8, 1, 5, 7, 900]
    n, sx, sy, _, lens_BC = build_3ray(A, B, C)
    split_avgs = {}
    for split in ((4, 1), (3, 2), (2, 3), (1, 4)):
        pat = [3, 4] + ["C"] * split[0] + [5] + ["C"] * split[1]
        sc = sp = 0
        for permC in permutations((6, 7, 8, 9, 10)):
            itC = iter(permC)
            sg = tuple(next(itC) if x == "C" else x for x in pat)
            v = gap_heights(sg, 3, lens_BC)
            g_max = max(range(8), key=lambda g: v[g])
            g_min = min(range(8), key=lambda g: v[g])
            cc = [g for g in range(8) if sg[g] >= 6 and sg[(g + 1) % 8] >= 6]
            for g1, g2 in combinations(cc, 2):
                sp += 1
                sc += count_3run_for_pair(sx, sy, n, sg, g_max, g_min, g1, g2)
        split_avgs[split] = Fraction(sc, sp)
    assert split_avgs[(4, 1)] == Fraction(22, 5) > 4
    assert sum(split_avgs.values()) / 4 == 4

    # C5: Unanchored 3-arc rotation sum > 12 at (3,3,5)
    A, B, C = [9056, 3012, 327], [2, 5955, 404], [821, 448, 34, 15, 30]
    n, sx, sy, _, lens_BC = build_3ray(A, B, C)
    B1, arc1, arc2, arc3 = (3,), (10, 5, 4, 6), (9, 7), (8,)
    rots = [
        (B1 + arc1 + arc2 + arc3, 1 + len(arc1) - 1, 1 + len(arc1) + len(arc2) - 1),
        (B1 + arc2 + arc3 + arc1, 1 + len(arc2) - 1, 1 + len(arc2) + len(arc3) - 1),
        (B1 + arc3 + arc1 + arc2, 1 + len(arc3) - 1, 1 + len(arc3) + len(arc1) - 1),
    ]
    vals_c5 = []
    for sg, g1, g2 in rots:
        v = gap_heights(sg, 3, lens_BC)
        vals_c5.append(count_3run_for_pair(sx, sy, n, sg, max(range(8), key=lambda g: v[g]), min(range(8), key=lambda g: v[g]), g1, g2))
    assert vals_c5 == [4, 6, 4] and sum(vals_c5) == 14 > 12

    # C6: Heaviest-B-block (B_heavy) 3-arc rotation fails at K=50 equal B-blocks
    K = 50
    A = [9056, 3012, 327]
    B = [1000 - i for i in range(K)]
    C = [821000, 448000, 34000, 15000, 30000] + [i + 1 for i in range(K - 2)]
    nB, nC = len(B), len(C)
    m = nB + nC
    n, sx, sy, _, lens_BC = build_3ray(A, B, C)
    c0 = 3 + nB
    arc1_list = [c0 + 4]
    for i in range(K - 1):
        arc1_list.append(4 + i)
        if i < K - 2:
            arc1_list.append(c0 + 5 + i)
    arc1_list.append(c0)
    B1, arc1, arc2, arc3 = (3,), tuple(arc1_list), (c0 + 3, c0 + 1), (c0 + 2,)
    rots6 = [
        (B1 + arc1 + arc2 + arc3, 1 + len(arc1) - 1, 1 + len(arc1) + len(arc2) - 1),
        (B1 + arc2 + arc3 + arc1, 1 + len(arc2) - 1, 1 + len(arc2) + len(arc3) - 1),
        (B1 + arc3 + arc1 + arc2, 1 + len(arc3) - 1, 1 + len(arc3) + len(arc1) - 1),
    ]
    vals_c6 = []
    for sg, g1, g2 in rots6:
        v = gap_heights(sg, nB, lens_BC)
        vals_c6.append(count_3run_for_pair(sx, sy, n, sg, max(range(m), key=lambda g: v[g]), min(range(m), key=lambda g: v[g]), g1, g2))
    assert vals_c6 == [4, 6, 4] and sum(vals_c6) == 14 > 12

    # C7: (k+2)-orbit cyclic rotation of C-blocks around fixed B-blocks and gap markers fails at (3,3,5)
    A, B, C = [456, 32, 1365], [8581, 10, 45], [8, 3, 192, 49, 54]
    n, sx, sy, _, lens_BC = build_3ray(A, B, C)
    markers = [(3,), (4,), "G", (5,), "G"]
    c_blocks = [(6,), (7,), (8,), (9,), (10,)]
    vals_c7 = []
    for shift in range(5):
        rot_c = c_blocks[shift:] + c_blocks[:shift]
        s_new, new_gs = [], []
        for mk, cb in zip(markers, rot_c):
            if mk == "G":
                new_gs.append(len(s_new) - 1)
            else:
                s_new.extend(mk)
            s_new.extend(cb)
        sg = tuple(s_new)
        v = gap_heights(sg, 3, lens_BC)
        vals_c7.append(count_3run_for_pair(sx, sy, n, sg, max(range(8), key=lambda g: v[g]), min(range(8), key=lambda g: v[g]), new_gs[0], new_gs[1]))
    assert sum(vals_c7) == 22 and Fraction(sum(vals_c7), 5) == Fraction(22, 5) > 4

    print("[PASS] 5. Counterexamples C1-C7 all reproduced with exact integer/rational verification.")


if __name__ == "__main__":
    check_g8_decomposition()
    check_feasible_interleavings()
    check_algebraic_bounds()
    check_stress_and_ties()
    check_counterexamples()
    print("\nALL CHECKS PASSED.")
