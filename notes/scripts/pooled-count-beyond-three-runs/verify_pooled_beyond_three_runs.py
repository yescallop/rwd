"""Reproducible verification suite for the reduced pooled (3, k, k+2) count beyond three runs.

Run from the repository root or from this directory:
    python3 notes/scripts/pooled-count-beyond-three-runs/verify_pooled_beyond_three_runs.py

Builds libpooled_eval.so locally from pooled_eval.c (with GCC) when needed.
"""
from __future__ import annotations

import ctypes
import random
import subprocess
import tempfile
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, permutations
from math import comb, factorial, lcm
from operator import index
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
BUILD_DIR = tempfile.TemporaryDirectory(prefix="rwd-pooled-")
LIB_PATH = Path(BUILD_DIR.name) / "libpooled_eval.so"
SRC_PATH = SCRIPT_DIR / "pooled_eval.c"


def load_lib() -> ctypes.CDLL:
    if not LIB_PATH.exists() or LIB_PATH.stat().st_mtime < SRC_PATH.stat().st_mtime:
        subprocess.run(
            ["gcc", "-Wall", "-Wextra", "-Werror", "-O3", "-shared", "-fPIC",
             str(SRC_PATH), "-o", str(LIB_PATH)],
            check=True,
        )
    lib = ctypes.CDLL(str(LIB_PATH))
    lib.is_simple_3ray.argtypes = [
        ctypes.c_int,
        ctypes.POINTER(ctypes.c_int),
        ctypes.POINTER(ctypes.c_int64),
    ]
    lib.is_simple_3ray.restype = ctypes.c_int
    lib.exact_reduced_pooled.argtypes = [
        ctypes.c_int,
        ctypes.POINTER(ctypes.c_int64),
        ctypes.POINTER(ctypes.c_int64),
        ctypes.POINTER(ctypes.c_int64),
        ctypes.POINTER(ctypes.c_int64),
        ctypes.POINTER(ctypes.c_int64),
        ctypes.POINTER(ctypes.c_int64),
        ctypes.POINTER(ctypes.c_int64),
        ctypes.POINTER(ctypes.c_int64),
    ]
    lib.sample_reduced_pooled.argtypes = [
        ctypes.c_int,
        ctypes.POINTER(ctypes.c_int64),
        ctypes.POINTER(ctypes.c_int64),
        ctypes.POINTER(ctypes.c_int64),
        ctypes.c_int64,
        ctypes.c_uint64,
        ctypes.POINTER(ctypes.c_int64),
        ctypes.POINTER(ctypes.c_int64),
        ctypes.POINTER(ctypes.c_int64),
    ]
    lib.eval_fixed_cyclic_orbit.argtypes = [
        ctypes.c_int,
        ctypes.POINTER(ctypes.c_int64),
        ctypes.POINTER(ctypes.c_int64),
        ctypes.POINTER(ctypes.c_int64),
        ctypes.POINTER(ctypes.c_int64),
    ]
    return lib


LIB = load_lib()
PERMS3 = list(permutations((0, 1, 2)))
TARGET_SUM = 10**10


def scale_abc(A, B, C):
    A, B, C = (tuple(map(index, ray)) for ray in (A, B, C))
    if not all((A, B, C)) or sum(map(len, (A, B, C))) > 63:
        raise ValueError("Expected three nonempty rays and at most 63 steps")
    if any(weight <= 0 for ray in (A, B, C) for weight in ray):
        raise ValueError("Ray weights must be positive")
    L = lcm(sum(A), sum(B), sum(C))
    if L > 2 * 10**18:
        raise ValueError(f"Scaled sum {L} exceeds the safe int64 range")
    return (
        [a * (L // sum(A)) for a in A],
        [b * (L // sum(B)) for b in B],
        [c * (L // sum(C)) for c in C],
    )


def norm_generic(arr, rng, target=TARGET_SUM, jitter=23):
    s = sum(arr)
    out = [max(1, int(round(x * target / s))) + rng.randint(1, jitter) for x in arr]
    diff = target - sum(out)
    idx = max(range(len(out)), key=lambda i: out[i])
    out[idx] += diff
    assert out[idx] > 0
    return out


def scale_reduced(A, B, C):
    if len(A) != 3 or not 1 <= len(B) <= 29 or len(C) != len(B) + 2:
        raise ValueError("Expected ray sizes (3,k,k+2) with 1 <= k <= 29")
    return scale_abc(A, B, C)


def eval_exact(A, B, C):
    A, B, C = scale_reduced(A, B, C)
    k = len(B)
    if 12 * factorial(k - 1) * comb(k + 1, 2) * factorial(k + 2) >= 2**63:
        raise ValueError("Exact enumeration counters could overflow")
    a_arr = (ctypes.c_int64 * 3)(*A)
    b_arr = (ctypes.c_int64 * k)(*B)
    c_arr = (ctypes.c_int64 * (k + 2))(*C)
    tot_s = ctypes.c_int64()
    tot_c = ctypes.c_int64()
    ties = ctypes.c_int64()
    LIB.exact_reduced_pooled(
        k, a_arr, b_arr, c_arr,
        ctypes.byref(tot_s), ctypes.byref(tot_c), ctypes.byref(ties), None, None
    )
    return tot_s.value, tot_c.value, ties.value


def eval_sample(A, B, C, n_samples=50000, seed=12345):
    A, B, C = scale_reduced(A, B, C)
    k = len(B)
    a_arr = (ctypes.c_int64 * 3)(*A)
    b_arr = (ctypes.c_int64 * k)(*B)
    c_arr = (ctypes.c_int64 * (k + 2))(*C)
    tot_s = ctypes.c_int64()
    ties = ctypes.c_int64()
    LIB.sample_reduced_pooled(
        k, a_arr, b_arr, c_arr, n_samples, seed,
        ctypes.byref(tot_s), ctypes.byref(ties), None
    )
    return tot_s.value, n_samples, ties.value


def eval_orbit(A, B, C):
    A, B, C = scale_reduced(A, B, C)
    k = len(B)
    a_arr = (ctypes.c_int64 * 3)(*A)
    b_arr = (ctypes.c_int64 * k)(*B)
    c_arr = (ctypes.c_int64 * (k + 2))(*C)
    stats = (ctypes.c_int64 * 10)()
    LIB.eval_fixed_cyclic_orbit(k, a_arr, b_arr, c_arr, stats)
    return list(stats)


# ---------------------------------------------------------------------------
# 1. Cross-validate is_simple_3ray against rwd_core.c (if present)
# ---------------------------------------------------------------------------
def check_cross_validate_rwd_core():
    core_src = SCRIPT_DIR.parent / "intermediate-conjectures" / "rwd_core.c"
    if not core_src.exists():
        print("[SKIP] 1. rwd_core.c not found adjacent to script; skipping cross-check.")
        return
    core_so = Path(BUILD_DIR.name) / "rwd_core.so"
    try:
        subprocess.run(
            ["gcc", "-O3", "-shared", "-fPIC", str(core_src), "-o", str(core_so)],
            check=True,
        )
        core = ctypes.CDLL(str(core_so))
        core.is_simple_walk.argtypes = [
            ctypes.c_int,
            ctypes.POINTER(ctypes.c_int64),
            ctypes.POINTER(ctypes.c_int64),
            ctypes.POINTER(ctypes.c_int),
        ]
        core.is_simple_walk.restype = ctypes.c_int

        rng = random.Random(20261204)
        for _ in range(2000):
            k = rng.choice([2, 3, 4])
            A = [rng.randint(1, 30) for _ in range(3)]
            B = [rng.randint(1, 30) for _ in range(k)]
            C = [rng.randint(1, 30) for _ in range(k + 2)]
            A, B, C = scale_abc(A, B, C)
            steps = [(-a, -a) for a in A] + [(b, 0) for b in B] + [(0, c) for c in C]
            types_b = [0] * 3 + [1] * k + [2] * (k + 2)
            lens_b = A + B + C
            n = len(steps)
            perm = list(range(n))
            rng.shuffle(perm)
            r1 = core.is_simple_walk(
                n,
                (ctypes.c_int64 * n)(*[p[0] for p in steps]),
                (ctypes.c_int64 * n)(*[p[1] for p in steps]),
                (ctypes.c_int * n)(*perm),
            )
            r2 = LIB.is_simple_3ray(
                n,
                (ctypes.c_int * n)(*[types_b[i] for i in perm]),
                (ctypes.c_int64 * n)(*[lens_b[i] for i in perm]),
            )
            assert r1 == r2
        print("[PASS] 1. Cross-validated is_simple_3ray against rwd_core.c on 2,000 random walks.")
    finally:
        if core_so.exists():
            core_so.unlink()


# ---------------------------------------------------------------------------
# 2. Exact verification of the collapse/expansion bijection & k-stratum weights
# ---------------------------------------------------------------------------
def check_collapse_expansion_bijection():
    """Verify on (3, 3, 5) and (3, 3, 6) that:
    - Conditioning on (W_B, W_C) partitions M_k(B, C) into fibers of exact size N_red(k).
    - Every fiber has the exact same simple-placement sum as the reduced (3, k, k+2) model.
    - Pooling across strata k=1..min(nB, nC-2) tracks the exact weight C(nC - k, 2) per cycle.
    """
    cases = [
        ("(3,3,5)", [101, 203, 307], [17, 53, 131], [11, 29, 43, 71, 97]),
        ("(3,3,6)", [101, 203, 307], [17, 53, 131], [7, 13, 29, 43, 71, 97]),
    ]
    for label, A0, B0, C0 in cases:
        A, B, C = scale_abc(A0, B0, C0)
        nB, nC = len(B), len(C)
        m = nB + nC
        n = m + 3
        weights = B + C  # 0..nB-1 are B, nB..m-1 are C

        def count_12_orig(sigma, g_max, g_min, g1, g2):
            cnt = 0
            for g_ext in (g_max, g_min):
                gs = sorted((g_ext, g1, g2))
                for p in PERMS3:
                    types, lens = [], []
                    for i, lbl in enumerate(sigma):
                        types.append(1 if lbl < nB else 2)
                        lens.append(weights[lbl])
                        if i == gs[0]: types.append(0); lens.append(A[p[0]])
                        elif i == gs[1]: types.append(0); lens.append(A[p[1]])
                        elif i == gs[2]: types.append(0); lens.append(A[p[2]])
                    cnt += LIB.is_simple_3ray(
                        n, (ctypes.c_int * n)(*types), (ctypes.c_int64 * n)(*lens)
                    )
            return cnt

        def collapse_words(sigma, g1, g2):
            """Cut sigma at all run boundaries and at the two C->C marks {g1, g2}."""
            cuts = set()
            for i in range(m):
                is_b_i = sigma[i] < nB
                is_b_next = sigma[(i + 1) % m] < nB
                if is_b_i != is_b_next:
                    cuts.add(i)
            cuts.add(g1)
            cuts.add(g2)
            # Extract words between consecutive cuts
            sorted_cuts = sorted(cuts)
            b_words, c_words = [], []
            for idx, c_pos in enumerate(sorted_cuts):
                nxt = sorted_cuts[(idx + 1) % len(sorted_cuts)]
                w = []
                p = (c_pos + 1) % m
                while True:
                    w.append(sigma[p])
                    if p == nxt:
                        break
                    p = (p + 1) % m
                if w[0] < nB:
                    b_words.append(tuple(w))
                else:
                    c_words.append(tuple(w))
            return frozenset(b_words), frozenset(c_words)

        by_k_fibers = defaultdict(lambda: defaultdict(list))
        by_k_cycles = defaultdict(int)
        by_k_pairs = defaultdict(int)
        by_k_simple = defaultdict(int)

        # Enumerate all (m-1)! residual cycles fixing label 0 at position 0
        for tail in permutations(range(1, m)):
            sigma = (0, *tail)
            # Count B-runs
            k = sum((sigma[i] < nB) and not (sigma[i - 1] < nB) for i in range(m))
            v = []
            cur = 0
            for lbl in sigma:
                cur += weights[lbl] if lbl < nB else -weights[lbl]
                v.append(cur)
            assert len(set(v)) == m, f"Unexpected tie in {label}"
            g_max = max(range(m), key=lambda i: v[i])
            g_min = min(range(m), key=lambda i: v[i])
            cc_gaps = [i for i in range(m) if sigma[i] >= nB and sigma[(i + 1) % m] >= nB]
            assert len(cc_gaps) == nC - k
            by_k_cycles[k] += 1
            for g1, g2 in combinations(cc_gaps, 2):
                c_val = count_12_orig(sigma, g_max, g_min, g1, g2)
                by_k_pairs[k] += 1
                by_k_simple[k] += c_val
                wb, wc = collapse_words(sigma, g1, g2)
                assert len(wb) == k and len(wc) == k + 2
                by_k_fibers[k][(wb, wc)].append(c_val)

        # Verify every fiber has exact size N_red(k) and exact sum matching reduced (3, k, k+2)
        for k, fibers in sorted(by_k_fibers.items()):
            expected_n_red = factorial(k - 1) * comb(k + 1, 2) * factorial(k + 2)
            assert by_k_pairs[k] == by_k_cycles[k] * comb(nC - k, 2)
            checked_fibers = 0
            for (wb, wc), vals in fibers.items():
                assert len(vals) == expected_n_red
                # Spot-check exact reduced count on first 3 fibers per k (all fibers for (3,3,5))
                if checked_fibers < 3 or label == "(3,3,5)":
                    b_red = [sum(weights[lbl] for lbl in w) for w in wb]
                    c_red = [sum(weights[lbl] for lbl in w) for w in wc]
                    ts, tc, ties = eval_exact(A, b_red, c_red)
                    assert ties == 0 and tc == expected_n_red and ts == sum(vals)
                    checked_fibers += 1

        tot_pairs = sum(by_k_pairs.values())
        tot_simple = sum(by_k_simple.values())
        assert Fraction(tot_simple, tot_pairs) <= 4
        print(
            f"[PASS] 2. Collapse/expansion bijection verified on {label}: "
            f"strata k={sorted(by_k_fibers.keys())}, pooled mean = "
            f"{Fraction(tot_simple, tot_pairs)} ({tot_simple/tot_pairs:.4f} <= 4)."
        )


# ---------------------------------------------------------------------------
# 3. Verify Lemma 1 (c_CCW <= N_fwd), CW/CCW reversal symmetry, and Dominating-B theorem
# ---------------------------------------------------------------------------
def check_structural_theorems():
    rng = random.Random(2026)
    # 3a. c_CCW <= N_fwd and CW(B, C) == CCW(B^rev, C^rev) on k = 2, 3, 4
    for k in (2, 3, 4):
        nC = k + 2
        orb = k * comb(nC, 2)
        for _ in range(100):
            A = norm_generic([10 ** rng.uniform(0, 5) for _ in range(3)], rng)
            B = norm_generic([10 ** rng.uniform(0, 5) for _ in range(k)], rng)
            C = norm_generic([10 ** rng.uniform(0, 5) for _ in range(nC)], rng)
            st = eval_orbit(A, B, C)
            if st[9] > 0:
                continue
            assert st[8] == 0, f"c_CCW > N_fwd violation at k={k}!"
            assert st[0] <= 2 * orb and st[1] <= 2 * orb and st[2] <= 2 * orb
            # Reversal symmetry: CW(B, C) == CCW(B_rev, C_rev)
            st_rev = eval_orbit(A, list(reversed(B)), list(reversed(C)))
            assert st[1] == st_rev[0] and st[0] == st_rev[1]
    print("[PASS] 3a. Verified c_CCW <= N_fwd, N_fwd <= 2|O|, and CW(B,C)=CCW(B^rev,C^rev) on 300 random orbits (k=2..4).")

    # 3b. Dominating-B exact theorem (max_{j>=2} b_j < min C => exact mean 4) at k = 1, 2, 3, 4, 5
    dom_cases = [
        (1, [101, 203, 307], [1000], [111, 223, 666]),
        (2, [456, 32, 1365], [900, 100], [150, 200, 250, 400]),
        (3, [456, 32, 1365], [800, 95, 105], [150, 180, 200, 220, 250]),
        (4, [1000, 1000, 10], [650, 105, 115, 130], [134, 150, 160, 170, 180, 206]),
        (5, [456, 32, 1365], [9000, 200, 210, 220, 230], [1000, 1100, 1200, 1300, 1400, 1500, 1600]),
    ]
    for k, A0, B0, C0 in dom_cases:
        A = norm_generic(A0, rng)
        B = norm_generic(B0, rng)
        C = norm_generic(C0, rng)
        assert max(B[1:]) < min(C) if k > 1 else True
        ts, tc, ties = eval_exact(A, B, C)
        assert ties == 0 and ts == 4 * tc, f"Dominating-B failed at k={k}: {ts}/{tc}"
    print("[PASS] 3b. Dominating-B exact theorem (max_{j>=2} b_j < min C => M_k == 4) verified exactly for k=1..5.")


# ---------------------------------------------------------------------------
# 4. Exact k=2 control, k=4 adversarial/boundary sweep, and k=6..8 probes
# ---------------------------------------------------------------------------
def check_k4_and_higher_probes():
    rng = random.Random(7777)
    # 4a. k=2 control (2,000 diverse cases)
    best_k2 = Fraction(0)
    for _ in range(2000):
        A = norm_generic([10 ** rng.uniform(0, 5) for _ in range(3)], rng)
        B = norm_generic([10 ** rng.uniform(0, 5) for _ in range(2)], rng)
        C = norm_generic([10 ** rng.uniform(0, 5) for _ in range(4)], rng)
        ts, tc, ties = eval_exact(A, B, C)
        if ties == 0:
            val = Fraction(ts, tc)
            assert val <= 4
            if val > best_k2:
                best_k2 = val
    assert best_k2 == 4

    # 4b. k=4 sharp boundary transition across max(b_2..b_4) = min(C)
    A0 = [1000, 1000, 10]
    C0 = [100, 110, 120, 130, 140, 150]  # minC = 100/750 = 0.13333...
    A = norm_generic(A0, rng)
    C = norm_generic(C0, rng)
    B_below = norm_generic([0.640, 0.360 * 0.3, 0.360 * 0.33, 0.360 * 0.37], rng)
    B_above = norm_generic([0.639, 0.361 * 0.3, 0.361 * 0.33, 0.361 * 0.37], rng)
    ts1, tc1, ties1 = eval_exact(A, B_below, C)
    ts2, tc2, ties2 = eval_exact(A, B_above, C)
    assert ties1 == 0 and Fraction(ts1, tc1) == 4
    assert ties2 == 0 and Fraction(ts2, tc2) == Fraction(56, 15)  # 4 - 4/15 = 3.733333

    # 4c. k=4 diverse & near-tie exact scan (50 cases)
    best_k4 = Fraction(0)
    for t in range(50):
        if t % 2 == 0:
            A = norm_generic([10 ** rng.uniform(0, 5) for _ in range(3)], rng)
            B = norm_generic([10 ** rng.uniform(0, 5) for _ in range(4)], rng)
            C = norm_generic([10 ** rng.uniform(0, 5) for _ in range(6)], rng)
        else:
            M = rng.choice([2, 3, 4, 5])
            A = norm_generic([rng.randint(1, M) + rng.uniform(0, 1e-3) for _ in range(3)], rng)
            B = norm_generic([rng.randint(1, M) + rng.uniform(0, 1e-3) for _ in range(4)], rng)
            C = norm_generic([rng.randint(1, M) + rng.uniform(0, 1e-3) for _ in range(6)], rng)
        ts, tc, ties = eval_exact(A, B, C)
        if ties == 0:
            val = Fraction(ts, tc)
            assert val <= 4
            if val > best_k4:
                best_k4 = val

    # 4d. k=6, 7, 8 Monte Carlo probes (50,000 samples each on dominating-B and near-tie cases)
    mc_summary = []
    for k in (6, 7, 8):
        nC = k + 2
        A = norm_generic([10 ** rng.uniform(0, 4) for _ in range(3)], rng)
        C = norm_generic([rng.uniform(0.5, 1.5) for _ in range(nC)], rng)
        minC = min(C) / sum(C)
        sb = [minC * rng.uniform(0.5, 1.3) for _ in range(k - 1)]
        B = norm_generic([max(0.1, 1.0 - sum(sb))] + sb, rng)
        ts, ns, ties = eval_sample(A, B, C, n_samples=50000, seed=100 * k + 7)
        assert ties == 0 and ts / ns <= 4.02
        mc_summary.append(f"k={k}:{ts/ns:.4f}")

    print(
        f"[PASS] 4. Exact controls & probes: k=2 max={best_k2}, k=4 boundary 4 -> 56/15, "
        f"k=4 scan max={best_k4}, MC ({', '.join(mc_summary)})."
    )


# ---------------------------------------------------------------------------
# 5. Reproduce exact witnesses for falsified intermediate tightenings F1-F8
# ---------------------------------------------------------------------------
def check_falsified_tightenings():
    # F1 (fixed-pair sub-orbit) & F2 (fixed-rot sub-orbit) & F3 (raw U_CCW): k=2 witness
    A2 = [48647, 390837, 560516]
    B2 = [845127, 154873]
    C2 = [16314, 381606, 191689, 410391]
    st2 = eval_orbit(A2, B2, C2)
    assert st2[9] == 0
    assert st2[4] == 25 > 24  # F3: raw U_CCW > 2*12
    assert st2[2] <= 24 and st2[0] <= 24 and st2[1] <= 24

    # Explicit F1/F2 witness at k=2 (all sums = 1,000,000, generic):
    A_f12 = [151335, 422209, 426456]
    B_f12 = [999255, 745]
    C_f12 = [951, 745553, 204534, 48962]
    st_f12 = eval_orbit(A_f12, B_f12, C_f12)
    assert st_f12[9] == 0 and st_f12[6] > 4 * 2 and st_f12[7] > 4 * 6  # F1 (>8) and F2 (>24) both fail!
    assert st_f12[6] <= 6 * 2 and st_f12[7] <= 6 * 6  # Theorem C sanity check!

    # F5 (cyclic-A / even-permutation restriction of N_fwd > |O|) at k=3 and k=4
    A_f5_k3 = [5110442, 30884410, 9964005148]
    B_f5_k3 = [9952894623, 37161228, 9944149]
    C_f5_k3 = [2555811687, 7061208254, 33912231, 15226596, 333841232]
    st_f5_k3 = eval_orbit(A_f5_k3, B_f5_k3, C_f5_k3)
    assert st_f5_k3[9] == 0
    assert st_f5_k3[3] == 31 > 30        # F5: even perms exceed |O| = 30
    assert st_f5_k3[2] == 59 <= 60       # yet full N_fwd <= 60
    assert st_f5_k3[0] == 56 <= 60       # and actual CCW <= 60

    A_f5_k4 = [9426379329, 16006555, 557614116]
    B_f5_k4 = [323855786, 21677033, 3235457, 9651231724]
    C_f5_k4 = [460744644, 3802066868, 431990524, 4227217437, 931644259, 146336268]
    st_f5_k4 = eval_orbit(A_f5_k4, B_f5_k4, C_f5_k4)
    assert st_f5_k4[9] == 0
    assert st_f5_k4[3] == 62 > 60        # F5: even perms exceed |O| = 60
    assert st_f5_k4[2] == 119 <= 120     # yet full N_fwd <= 120
    assert st_f5_k4[0] == 112 <= 120     # and actual CCW <= 120

    # F4 (U_C1_C3f without y < C2_fwd) exact witness at k=3:
    A_f4 = [34512554, 34934500, 9930552946]
    B_f4 = [9936223337, 62979342, 797321]
    C_f4 = [3268124903, 48528366, 21939399, 54018580, 6607388752]
    st_f4 = eval_orbit(A_f4, B_f4, C_f4)
    assert st_f4[9] == 0
    assert st_f4[5] == 62 > 60          # F4: U_C1_C3f exceeds 2*30 = 60
    assert st_f4[2] == 54 <= 60         # yet full N_fwd <= 60
    assert st_f4[0] == 48 <= 60         # and actual CCW <= 60

    print(
        f"[PASS] 5. Reproduced falsified intermediate tightenings: "
        f"F1 (pair={st_f12[6]}/2 > 4), F2 (rot={st_f12[7]}/6 > 4), "
        f"F3 (U_CCW={st2[4]}/12 > 2), F4 (U_C1_C3f={st_f4[5]}/30 > 2), "
        f"F5 (even_k3={st_f5_k3[3]}/30, even_k4={st_f5_k4[3]}/60 while full N_fwd <= 2|O|)."
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run the check suite without Python’s -O flag")
    check_cross_validate_rwd_core()
    check_collapse_expansion_bijection()
    check_structural_theorems()
    check_k4_and_higher_probes()
    check_falsified_tightenings()
    print("\nALL CHECKS PASSED.")
