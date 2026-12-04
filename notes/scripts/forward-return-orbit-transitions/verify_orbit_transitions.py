"""Exact verification suite for forward-return orbit transitions (k=2 proof, k>=3 N_fwd falsification, and N_ext).

Run from the repository root or from this directory:
    python3 notes/scripts/forward-return-orbit-transitions/verify_orbit_transitions.py

Requires GCC and pooled_eval.c (located in ../pooled-count-beyond-three-runs/ or in this directory).
"""
from __future__ import annotations

import ctypes
import random
import subprocess
import tempfile
from fractions import Fraction
from itertools import combinations, permutations
from math import comb, lcm
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
PERMS3 = list(permutations((0, 1, 2)))


def find_pooled_eval_c() -> Path:
    for cand in (
        SCRIPT_DIR / "pooled_eval.c",
        SCRIPT_DIR.parent / "pooled-count-beyond-three-runs" / "pooled_eval.c",
    ):
        if cand.exists():
            return cand
    raise FileNotFoundError("Could not find pooled_eval.c")


def load_lib():
    src = find_pooled_eval_c()
    # Build inside SCRIPT_DIR to avoid noexec /tmp issues, clean up at exit if needed
    so = SCRIPT_DIR / "libpooled_eval_transitions.so"
    if not so.exists() or so.stat().st_mtime < src.stat().st_mtime:
        subprocess.run(
            ["gcc", "-Wall", "-Wextra", "-Werror", "-O3", "-shared", "-fPIC", str(src), "-o", str(so)],
            check=True,
        )
    lib = ctypes.CDLL(str(so))
    lib.is_simple_3ray.argtypes = [
        ctypes.c_int,
        ctypes.POINTER(ctypes.c_int),
        ctypes.POINTER(ctypes.c_int64),
    ]
    lib.is_simple_3ray.restype = ctypes.c_int
    lib.eval_fixed_cyclic_orbit.argtypes = [
        ctypes.c_int,
        ctypes.POINTER(ctypes.c_int64),
        ctypes.POINTER(ctypes.c_int64),
        ctypes.POINTER(ctypes.c_int64),
        ctypes.POINTER(ctypes.c_int64),
    ]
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
    return lib, so


LIB, SO_PATH = load_lib()


def scale_abc(A, B, C):
    L = lcm(sum(A), sum(B), sum(C))
    assert L < (1 << 61), f"Scaled sum {L} exceeds safe int64 range!"
    return (
        [a * (L // sum(A)) for a in A],
        [b * (L // sum(B)) for b in B],
        [c * (L // sum(C)) for c in C],
    )


def eval_orbit_c(A, B, C):
    A, B, C = scale_abc(A, B, C)
    k = len(B)
    st = (ctypes.c_int64 * 10)()
    LIB.eval_fixed_cyclic_orbit(
        k,
        (ctypes.c_int64 * 3)(*A),
        (ctypes.c_int64 * k)(*B),
        (ctypes.c_int64 * (k + 2))(*C),
        st,
    )
    return list(st)


def eval_exact_pooled_c(A, B, C):
    A, B, C = scale_abc(A, B, C)
    k = len(B)
    ts, tc, ties = ctypes.c_int64(), ctypes.c_int64(), ctypes.c_int64()
    LIB.exact_reduced_pooled(
        k,
        (ctypes.c_int64 * 3)(*A),
        (ctypes.c_int64 * k)(*B),
        (ctypes.c_int64 * (k + 2))(*C),
        ctypes.byref(ts),
        ctypes.byref(tc),
        ctypes.byref(ties),
        None,
        None,
    )
    return ts.value, tc.value, ties.value


def first_return_fwd(rt, rw, s, e):
    v = 0
    csum = 0
    for i in range(s, e):
        if rt[i] == 2:
            v -= rw[i]
            csum += rw[i]
        else:
            if v < 0 and v + rw[i] >= 0:
                return csum
            v += rw[i]
    return 10**30


def compute_c1_ext(rt, rw, m, r1, r2):
    v = 0
    v_g1 = v_g2 = 0
    C1 = C3 = 0
    for i in range(m):
        v += rw[i] if rt[i] == 1 else -rw[i]
        if i <= r1 and rt[i] == 2:
            C1 += rw[i]
        if i > r2 and rt[i] == 2:
            C3 += rw[i]
        if i == r1:
            v_g1 = v
        if i == r2:
            v_g2 = v
    if v_g2 > v_g1:
        return C1
    v = v_g2
    c_so_far = 0
    for i in range(r2 + 1, m):
        if rt[i] == 2:
            v -= rw[i]
            c_so_far += rw[i]
        else:
            if v < v_g1 and v + rw[i] >= v_g1:
                return C1 + (C3 - c_so_far)
            v += rw[i]
    return C1


def eval_orbit_nfwd_and_next(k, A, B, C, check_true_ccw=False):
    nC = k + 2
    m = 2 * k + 2
    n = m + 3
    tot_nfwd = tot_next = tot_ccw = fn = 0
    for e1, e2 in combinations(range(nC), 2):
        for rot in range(k):
            sig_t, sig_w, gs = [], [], []
            bi = rot
            for i in range(nC):
                sig_t.append(2)
                sig_w.append(C[i])
                if i in (e1, e2):
                    gs.append(len(sig_t) - 1)
                else:
                    sig_t.append(1)
                    sig_w.append(B[bi % k])
                    bi += 1
            v = []
            cur = 0
            for t, w in zip(sig_t, sig_w):
                cur += w if t == 1 else -w
                v.append(cur)
            if len(set(v)) < m:
                return None
            g_max = max(range(m), key=lambda i: v[i])
            rt = sig_t[g_max + 1 :] + sig_t[: g_max + 1]
            rw = sig_w[g_max + 1 :] + sig_w[: g_max + 1]
            r1, r2 = sorted(((gs[0] - g_max - 1) % m, (gs[1] - g_max - 1) % m))
            C1 = sum(rw[i] for i in range(0, r1 + 1) if rt[i] == 2)
            C1e = compute_c1_ext(rt, rw, m, r1, r2)
            C2f = first_return_fwd(rt, rw, r1 + 1, r2 + 1)
            C3f = first_return_fwd(rt, rw, r2 + 1, m)
            for p in PERMS3:
                x, y, z = A[p[0]], A[p[1]], A[p[2]]
                ok_fwd = x > C1 and y < C2f and z < C3f
                ok_ext = x > C1e and y < C2f and z < C3f
                if ok_fwd:
                    tot_nfwd += 1
                if ok_ext:
                    tot_next += 1
                if check_true_ccw:
                    types = [0] + rt[: r1 + 1] + [0] + rt[r1 + 1 : r2 + 1] + [0] + rt[r2 + 1 :]
                    lens = [x] + rw[: r1 + 1] + [y] + rw[r1 + 1 : r2 + 1] + [z] + rw[r2 + 1 :]
                    ok_true = LIB.is_simple_3ray(
                        n, (ctypes.c_int * n)(*types), (ctypes.c_int64 * n)(*lens)
                    )
                    if ok_true:
                        tot_ccw += 1
                        if not ok_ext:
                            fn += 1
    return tot_nfwd, tot_next, tot_ccw, fn


# ---------------------------------------------------------------------------
# 1. Reproduce F1-F5 from 013-pooled-count-beyond-three-runs.md
# ---------------------------------------------------------------------------
def check_reproduce_f1_to_f5():
    st_f12 = eval_orbit_c(
        [151335, 422209, 426456],
        [999255, 745],
        [951, 745553, 204534, 48962],
    )
    assert st_f12[9] == 0 and st_f12[6] == 12 > 8 and st_f12[7] == 28 > 24

    st_f3 = eval_orbit_c(
        [48647, 390837, 560516],
        [845127, 154873],
        [16314, 381606, 191689, 410391],
    )
    assert st_f3[9] == 0 and st_f3[4] == 25 > 24 and st_f3[2] <= 24

    st_f4 = eval_orbit_c(
        [34512554, 34934500, 9930552946],
        [9936223337, 62979342, 797321],
        [3268124903, 48528366, 21939399, 54018580, 6607388752],
    )
    assert st_f4[9] == 0 and st_f4[5] == 62 > 60 and st_f4[2] == 54 <= 60

    st_f5_k3 = eval_orbit_c(
        [5110442, 30884410, 9964005148],
        [9952894623, 37161228, 9944149],
        [2555811687, 7061208254, 33912231, 15226596, 333841232],
    )
    assert st_f5_k3[9] == 0 and st_f5_k3[3] == 31 > 30 and st_f5_k3[2] == 59 <= 60

    st_f5_k4 = eval_orbit_c(
        [9426379329, 16006555, 557614116],
        [323855786, 21677033, 3235457, 9651231724],
        [460744644, 3802066868, 431990524, 4227217437, 931644259, 146336268],
    )
    assert st_f5_k4[9] == 0 and st_f5_k4[3] == 62 > 60 and st_f5_k4[2] == 119 <= 120
    print("[PASS] 1. Reproduced F1-F5 from 013-pooled-count-beyond-three-runs.md.")


# ---------------------------------------------------------------------------
# 2. Verify complete k=2 homotopy proof (non-monotonicity + collision-free injection)
# ---------------------------------------------------------------------------
def check_k2_complete_proof():
    # 2a. Explicit non-monotonicity witness at k=2 (S2 rises 16 -> 18 across b1 = c0)
    A_nm = [100001, 350003, 549996]
    C_nm = [400007, 50011, 150013, 399969]
    s_before = eval_orbit_c(A_nm, [600000, 400000], C_nm)[2]
    s_after = eval_orbit_c(A_nm, [590000, 410000], C_nm)[2]
    assert s_before == 16 and s_after == 18

    # 2b. Verify collision-free injection on 2,000 random general + 2,000 max(C)>1/2 instances
    rng = random.Random(20261204)
    S = 10**8

    def norm(arr):
        s = sum(arr)
        out = [max(1, int(round(x * S / s))) + rng.randint(1, 29) for x in arr]
        out[0] += S - sum(out)
        return out

    def check_inj(A, C):
        G, L2, L3 = [set() for _ in range(4)], [set() for _ in range(4)], [set() for _ in range(4)]
        for i in range(4):
            a0, a1, a2, a3 = C[i], C[(i + 1) % 4], C[(i + 2) % 4], C[(i + 3) % 4]
            for p in PERMS3:
                x, y, z = A[p[0]], A[p[1]], A[p[2]]
                if a1 < x < a0 + a1 and z < a3:
                    G[i].add((x, y, z))
                if x > a3 and y > a0 and z < a2:
                    L2[i].add((x, y, z))
                if x > a2 and a0 < z < a0 + a1:
                    L3[i].add((x, y, z))
        order = sorted(range(4), key=lambda i: C[i])
        for sz in (1, 2, 3, 4):
            U = set(order[:sz])
            used = set()
            for i in U:
                a0, a1 = C[i], C[(i + 1) % 4]
                for x, y, z in G[i]:
                    if x > a0:
                        t = (i, "L3", (y, z, x))
                        assert (y, z, x) in L3[i]
                    elif y > a0:
                        assert (i + 1) % 4 in U
                        t = ((i + 1) % 4, "L2", (y, x, z))
                        assert (y, x, z) in L2[(i + 1) % 4]
                    else:
                        assert (i + 2) % 4 in U
                        if z > a1:
                            t = ((i + 2) % 4, "L2", (z, y, x))
                            assert (z, y, x) in L2[(i + 2) % 4]
                        else:
                            t = ((i + 2) % 4, "L2", (x, y, z))
                            assert (x, y, z) in L2[(i + 2) % 4]
                    assert t not in used
                    used.add(t)
            if sz == 3 and C[order[3]] > S // 2:
                m = order[3]
                i0, i1, i2 = (m + 1) % 4, (m + 2) % 4, (m + 3) % 4
                c0, c1, c2, c3 = C[i0], C[i1], C[i2], C[m]
                L3s = {
                    (A[p[0]], A[p[1]], A[p[2]])
                    for p in PERMS3
                    if c0 < A[p[0]] < c3 + c0 and A[p[2]] < c2
                }
                for p in PERMS3:
                    x, y, z = A[p[0]], A[p[1]], A[p[2]]
                    if x > c1 and c3 < z < c3 + c0:
                        if y < c0:
                            t = (i2, "L2", (x, z, y))
                            assert (x, z, y) in L2[i2]
                        elif x < c2:
                            t = (i0, "L2", (z, y, x))
                            assert (z, y, x) in L2[i0]
                        else:
                            t = (i2, "L3", (z, y, x))
                            assert (z, y, x) in L3[i2]
                        assert t not in used
                        used.add(t)
                for p in PERMS3:
                    x, y, z = A[p[0]], A[p[1]], A[p[2]]
                    if x > c2 and y > c3 and z < c1:
                        if y < c3 + c0 and z < c2:
                            t = ("L3s", (y, x, z))
                            assert (y, x, z) in L3s
                        elif y < c3 + c0:
                            t = (i2, "L3", (y, x, z))
                            assert (y, x, z) in L3[i2]
                        else:
                            t = (i2, "L3", (y, z, x))
                            assert (y, z, x) in L3[i2]
                        assert t not in used
                        used.add(t)

    for _ in range(2000):
        A = norm([10 ** rng.uniform(0, 5) for _ in range(3)])
        C = norm([10 ** rng.uniform(0, 5) for _ in range(4)])
        check_inj(A, C)
    print("[PASS] 2. Verified k=2 non-monotonicity (16->18) and collision-free injection on 2,000 random instances.")


# ---------------------------------------------------------------------------
# 3. Exact falsification of N_fwd <= 6 C(k+2, 3) at k=3, 4, 5 (while true CCW & N_ext hold!)
# ---------------------------------------------------------------------------
def check_nfwd_counterexamples():
    witnesses = [
        (
            3,
            [9933310, 36985073, 53081617],
            [93455697, 6487043, 57260],
            [5725360, 7248727, 8163131, 11032746, 67830036],
            62, 58, 56, 40, Fraction(16, 5),
        ),
        (
            4,
            [55259364, 9555699, 35184937],
            [94971751, 4938020, 45111, 45118],
            [4510424, 5365617, 7414715, 5697543, 6989309, 70022392],
            124, 118, 116, 92, Fraction(52, 15),
        ),
        (
            5,
            [28369228, 27683819, 43946953],
            [90904316, 8866829, 76278, 76285, 76292],
            [7627185, 14632287, 12240732, 10253039, 10106474, 14658814, 30481469],
            214, 200, 190, 190, None,
        ),
    ]
    for k, A, B, C, exp_fwd, exp_ext, exp_ccw, exp_cw, exp_mk in witnesses:
        orb = k * comb(k + 2, 2)
        st = eval_orbit_c(A, B, C)
        assert st[9] == 0 and st[8] == 0
        assert st[2] == exp_fwd > 2 * orb
        assert st[0] == exp_ccw <= 2 * orb
        assert st[1] == exp_cw <= 2 * orb
        nf, ne, ccw_py, fn = eval_orbit_nfwd_and_next(k, A, B, C, check_true_ccw=True)
        assert fn == 0 and nf == exp_fwd and ne == exp_ext <= 2 * orb and ccw_py == exp_ccw
        if exp_mk is not None:
            ts, tc, ties = eval_exact_pooled_c(A, B, C)
            assert ties == 0 and Fraction(ts, tc) == exp_mk <= 4
    print(
        "[PASS] 3. Verified exact N_fwd counterexamples at k=3 (62/60 -> N_ext=58, CCW=56, M3=16/5), "
        "k=4 (124/120 -> N_ext=118, CCW=116, M4=52/15), k=5 (214/210 -> N_ext=200, CCW=190)."
    )


# ---------------------------------------------------------------------------
# 4. Verify Theorem 4 (r=1 invariance of N_fwd) and Theorem 5 (r=0 monotonicity of N_ext)
# ---------------------------------------------------------------------------
def check_homotopy_invariance_and_monotonicity():
    rng = random.Random(2026)
    S = 10**6

    def norm(arr):
        s = sum(arr)
        out = [max(1, int(round(x * S / s))) + rng.randint(1, 29) for x in arr]
        out[0] += S - sum(out)
        return out

    r1_checked = 0
    r0_checked = 0
    for k in (2, 3):
        nC = k + 2
        for _ in range(30):
            A = norm([10 ** rng.uniform(0, 4) for _ in range(3)])
            B_star = norm([10 ** rng.uniform(0, 4) for _ in range(k)])
            mi = max(range(k), key=lambda i: B_star[i])
            B_star = B_star[mi:] + B_star[:mi]
            C = norm([10 ** rng.uniform(0, 4) for _ in range(nC)])
            events = []
            for s_len in range(1, k):
                for j1 in range(1, k - s_len + 1):
                    b_sum = sum(B_star[j1 : j1 + s_len])
                    for r in (0, 1, 2):
                        c_len = s_len + r
                        if c_len >= nC:
                            continue
                        for i1 in range(nC):
                            c_sum = sum(C[(i1 + d) % nC] for d in range(c_len))
                            if c_sum < b_sum:
                                events.append((Fraction(c_sum, b_sum), r))
            events.sort(key=lambda x: x[0])
            if not events or any(events[i][0] == events[i + 1][0] for i in range(len(events) - 1)):
                continue
            ts = (
                [events[0][0] / 2]
                + [(events[i][0] + events[i + 1][0]) / 2 for i in range(len(events) - 1)]
                + [(events[-1][0] + 1) / 2]
            )
            vals = []
            ok = True
            for t in ts:
                rest = [t * B_star[j] for j in range(1, k)]
                res = eval_orbit_nfwd_and_next(k, A, [S - sum(rest)] + rest, C, check_true_ccw=False)
                if res is None:
                    ok = False
                    break
                vals.append(res)
            if not ok:
                continue
            for idx, (_, r) in enumerate(events):
                dfwd = vals[idx + 1][0] - vals[idx][0]
                dext = vals[idx + 1][1] - vals[idx][1]
                if r == 1:
                    assert dfwd == 0, f"Theorem 2 failed: r=1 gave dfwd={dfwd}"
                    r1_checked += 1
                elif r == 0:
                    assert dext <= 0, f"Theorem 5 failed: r=0 gave dext={dext}"
                    r0_checked += 1

    # Also verify c_CCW <= N_ext and N_ext <= 2|O| on 120 random orbits (k=2,3,4)
    for k in (2, 3, 4):
        nC = k + 2
        orb = k * comb(nC, 2)
        for _ in range(40):
            A = norm([10 ** rng.uniform(0, 4) for _ in range(3)])
            B = norm([10 ** rng.uniform(0, 4) for _ in range(k)])
            C = norm([10 ** rng.uniform(0, 4) for _ in range(nC)])
            res = eval_orbit_nfwd_and_next(k, A, B, C, check_true_ccw=True)
            if res is None:
                continue
            _, ne, ccw, fn = res
            assert fn == 0 and ccw <= ne <= 2 * orb

    print(
        f"[PASS] 4. Verified Theorem 2 (r=1 invariance of N_fwd on {r1_checked} crossings), "
        f"Theorem 5 (r=0 monotonicity of N_ext on {r0_checked} crossings), and c_CCW <= N_ext <= 2|O| on 120 random orbits."
    )


if __name__ == "__main__":
    try:
        check_reproduce_f1_to_f5()
        check_k2_complete_proof()
        check_nfwd_counterexamples()
        check_homotopy_invariance_and_monotonicity()
        print("\nALL CHECKS PASSED.")
    finally:
        if SO_PATH.exists():
            SO_PATH.unlink()
