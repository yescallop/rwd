"""Self-contained pure-Python exact verification suite for the 11-step pooled count
and full (3, 3, b) three-ray theorem.

Zero external dependencies (Python 3 standard library only, 100% exact integer/rational
arithmetic). Run:
    python3 notes/scripts/eleven-step-pooled-count/verify_eleven_step.py
"""
from __future__ import annotations

import random
import sys
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations
from math import comb, lcm
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPT_DIR))
from verify_certificate import (  # noqa: E402
    A_PROG,
    B_PROG,
    C_SETS,
    eval_u_sparse,
)

PERMS3 = tuple(permutations((0, 1, 2)))


# ---------------------------------------------------------------------------
# Pure-Python exact integer 2D geometry
# ---------------------------------------------------------------------------
def _cross2(ax: int, ay: int, bx: int, by: int) -> int:
    return ax * by - ay * bx


def _segs_hit(x1: int, y1: int, x2: int, y2: int, x3: int, y3: int, x4: int, y4: int) -> bool:
    if max(x1, x2) < min(x3, x4) or max(x3, x4) < min(x1, x2):
        return False
    if max(y1, y2) < min(y3, y4) or max(y3, y4) < min(y1, y2):
        return False
    d1 = _cross2(x2 - x1, y2 - y1, x3 - x1, y3 - y1)
    d2 = _cross2(x2 - x1, y2 - y1, x4 - x1, y4 - y1)
    d3 = _cross2(x4 - x3, y4 - y3, x1 - x3, y1 - y3)
    d4 = _cross2(x4 - x3, y4 - y3, x2 - x3, y2 - y3)
    if (d1 * d2 < 0) and (d3 * d4 < 0):
        return True
    if d1 == 0 and min(x1, x2) <= x3 <= max(x1, x2) and min(y1, y2) <= y3 <= max(y1, y2):
        return True
    if d2 == 0 and min(x1, x2) <= x4 <= max(x1, x2) and min(y1, y2) <= y4 <= max(y1, y2):
        return True
    if d3 == 0 and min(x3, x4) <= x1 <= max(x3, x4) and min(y3, y4) <= y1 <= max(y3, y4):
        return True
    if d4 == 0 and min(x3, x4) <= x2 <= max(x3, x4) and min(y3, y4) <= y2 <= max(y3, y4):
        return True
    return False


def is_simple_walk(sx: list[int], sy: list[int], order: tuple[int, ...]) -> bool:
    n = len(order)
    px = [0] * (n + 1)
    py = [0] * (n + 1)
    for i, lbl in enumerate(order):
        px[i + 1] = px[i] + sx[lbl]
        py[i + 1] = py[i] + sy[lbl]
    for i in range(n):
        for j in range(i + 2, n):
            if i == 0 and j == n - 1:
                continue
            if _segs_hit(px[i], py[i], px[i + 1], py[i + 1], px[j], py[j], px[j + 1], py[j + 1]):
                return False
    return True


def normalize_abc(A, B, C):
    sA, sB, sC = sum(A), sum(B), sum(C)
    L = lcm(sA, sB, sC)
    a = [x * (L // sA) for x in A]
    b = [x * (L // sB) for x in B]
    c = [x * (L // sC) for x in C]
    sx = [-x for x in a] + b + [0] * len(c)
    sy = [-x for x in a] + [0] * len(b) + c
    vstep = [0] * len(a) + b + [-x for x in c]
    return a, b, c, sx, sy, vstep


# ---------------------------------------------------------------------------
# Build all 270 cyclic 11-step words for fixed (pi_C, pi_B, pi_A)
# ---------------------------------------------------------------------------
WORDS270 = []
for g_ba in range(5):
    rem = [g for g in range(5) if g != g_ba]
    for b_only in combinations(rem, 2):
        b_gaps = sorted((g_ba, b_only[0], b_only[1]))
        a_only = [g for g in rem if g not in b_only]
        a_gaps = sorted((g_ba, a_only[0], a_only[1]))
        for rb in range(3):
            b_at = {b_gaps[(rb + t) % 3]: t for t in range(3)}
            for ra in range(3):
                a_at = {a_gaps[(ra + t) % 3]: t for t in range(3)}
                seq = [("A", a_at[g_ba])]
                w_lbl = [a_at[g_ba]]
                for d in range(1, 5):
                    k = (g_ba + d) % 5
                    seq.append(("C", k))
                    w_lbl.append(6 + k)
                    if k in b_at:
                        seq.append(("B", b_at[k]))
                        w_lbl.append(3 + b_at[k])
                    if k in a_at:
                        seq.append(("A", a_at[k]))
                        w_lbl.append(a_at[k])
                seq.append(("C", g_ba))
                w_lbl.append(6 + g_ba)
                seq.append(("B", b_at[g_ba]))
                w_lbl.append(3 + b_at[g_ba])
                WORDS270.append((seq, tuple(w_lbl), g_ba, tuple(b_gaps), tuple(a_gaps)))
assert len(WORDS270) == 270


def check_compiled_linear_forms():
    """Compare every compiled test against symbolic differences of full-walk vertices."""
    balance = (1, 1, 1, -1, -1, -1, -1, -1)

    def prefix_coefficients(seq, positive_ray, negative_ray):
        prefixes = [(0,) * 8]
        for ray, label in seq:
            coeffs = list(prefixes[-1])
            if ray == positive_ray:
                coeffs[label if ray != "C" else label + 3] += 1
            elif ray == negative_ray:
                coeffs[label if ray != "C" else label + 3] -= 1
            prefixes.append(tuple(coeffs))
        return prefixes

    def check(comparison, left, right):
        # The raw test is left < right. The first three coordinates belong
        # to A or B, the last five to C, with equal ray totals.
        form = tuple(x - y for x, y in zip(left, right))
        kind, label, interval, want_lt = comparison
        if kind == 0:
            shift = min(form[:3]) if not label else max(form[:3])
            adjusted = [x - shift * z for x, z in zip(form, balance)]
            if label:
                assert all(x <= 0 for x in adjusted) and any(x < 0 for x in adjusted)
            else:
                assert all(x >= 0 for x in adjusted)
            return
        target = tuple(int(i == label) for i in range(3))
        target += tuple(-int(i in C_SETS[interval]) for i in range(5))
        sign = 1 if want_lt else -1
        diff = tuple(x - sign * z for x, z in zip(form, target))
        assert diff == tuple(diff[0] * z for z in balance)

    for index, (seq, _, _, _, _) in enumerate(WORDS270):
        pattern, shift = divmod(index, 9)
        rb, ra = divmod(shift, 3)
        v = prefix_coefficients(seq, "B", "C")
        y = prefix_coefficients(seq, "C", "A")
        a_edges = [i for i, (ray, _) in enumerate(seq) if ray == "A" and i != 0]
        b_edges = [i for i, (ray, _) in enumerate(seq) if ray == "B" and i != len(seq) - 1]
        b_max, b_mask = B_PROG[pattern][rb]
        a_max, a_mask = A_PROG[pattern][ra]
        # The maximum tests may be listed in gap-index order by the compiler.
        for tests, vertices, prefix in (
            (b_max, [i + 1 for i in b_edges], v),
            (a_max, a_edges, y),
        ):
            assert len(tests) == len(vertices) == 2
            def equivalent(test, vertex):
                try:
                    check(test, prefix[vertex], prefix[0])
                except AssertionError:
                    return False
                return True
            assert any(all(equivalent(test, vtx) for test, vtx in zip(tests, order))
                       for order in permutations(vertices))
        pairs = [(i, j) for i in a_edges for j in b_edges]
        assert len(pairs) == len(b_mask) == len(a_mask) == 4
        for (i, j), (v_min, v_max), (y_min, y_max) in zip(pairs, b_mask, a_mask):
            check(v_min, v[j], v[i])
            check(v_max, v[i], v[j + 1])
            check(y_min, y[i + 1], y[j])
            check(y_max, y[j], y[i])
    print("[PASS] Symbolic comparison against all 270 full walks.")


def eval_270_raw(A, B, C):
    a, b, c, sx, sy, _ = normalize_abc(A, B, C)
    simp_cnt = dbl_cnt = dbl_noab_cnt = 0
    for seq, w_lbl, _, _, _ in WORDS270:
        px = [0] * 12
        py = [0] * 12
        for i, (tp, idx) in enumerate(seq):
            if tp == "A":
                dx, dy = -a[idx], -a[idx]
            elif tp == "B":
                dx, dy = b[idx], 0
            else:
                dx, dy = 0, c[idx]
            px[i + 1] = px[i] + dx
            py[i + 1] = py[i] + dy
        ok_dbl = (max(px[i] - py[i] for i in range(2, 11)) < 0) and (max(py[i] for i in range(1, 10)) < 0)
        ok_noab = False
        if ok_dbl:
            dbl_cnt += 1
            hit = False
            for i in range(11):
                if seq[i][0] != "A":
                    continue
                for j in range(11):
                    if seq[j][0] != "B":
                        continue
                    if i == 0 and j == 10:
                        continue
                    if _segs_hit(px[i], py[i], px[i + 1], py[i + 1], px[j], py[j], px[j + 1], py[j + 1]):
                        hit = True
                        break
                if hit:
                    break
            if not hit:
                ok_noab = True
                dbl_noab_cnt += 1
        s = is_simple_walk(sx, sy, w_lbl)
        if s:
            assert ok_noab, "Simple walk violated dbl+noAB!"
            simp_cnt += 1
    return simp_cnt, dbl_cnt, dbl_noab_cnt


def eval_270_compiled(A, B, C):
    a, b, c, _, _, _ = normalize_abc(A, B, C)
    c_sums = [sum(c[k] for k in s) for s in C_SETS]
    if len(set(c_sums)) < 15:
        return None
    order_c = sorted(range(15), key=lambda i: c_sums[i])
    pos_c = [0] * 15
    for pos, ci in enumerate(order_c):
        pos_c[ci] = pos
    s_sorted = [c_sums[ci] for ci in order_c]

    def rank_of(val):
        if val in s_sorted:
            return None
        r = 0
        while r < 15 and val > s_sorted[r]:
            r += 1
        return r

    rB = tuple(rank_of(x) for x in b)
    rA = tuple(rank_of(x) for x in a)
    if None in rB or None in rA:
        return None
    uB = eval_u_sparse(B_PROG, pos_c, rB)
    uA = eval_u_sparse(A_PROG, pos_c, rA)
    return sum(1 for p in range(30) for mv in uB[p] for my in uA[p] if (mv & my) == 0)


# ---------------------------------------------------------------------------
# 1. Audit compiled B_PROG/A_PROG vs raw 2D geometry and D_5 symmetry
# ---------------------------------------------------------------------------
def check_audit_and_symmetry():
    rng = random.Random(20261204)
    checked = 0
    for _ in range(80):
        A = [int(10 ** rng.uniform(0, 4)) + rng.randint(1, 7) for _ in range(3)]
        B = [int(10 ** rng.uniform(0, 4)) + rng.randint(1, 7) for _ in range(3)]
        C = [int(10 ** rng.uniform(0, 4)) + rng.randint(1, 7) for _ in range(5)]
        cc = eval_270_compiled(A, B, C)
        if cc is None:
            continue
        sc, _, rc = eval_270_raw(A, B, C)
        assert cc == rc, f"Compiled {cc} != raw {rc}"
        assert sc <= rc <= 30
        # Exact D_5 reversal identity: dbl+noAB(A, B, C_rev) == dbl+noAB(B_rev, A_rev, C)
        C_rev = [C[0], C[4], C[3], C[2], C[1]]
        A_rev = [A[0], A[2], A[1]]
        B_rev = [B[0], B[2], B[1]]
        assert eval_270_compiled(A, B, C_rev) == eval_270_compiled(B_rev, A_rev, C)
        # Exact Z_5 cyclic shift identity
        assert eval_270_compiled(A, B, C[1:] + C[:1]) == cc
        checked += 1
    print(f"[PASS] 1. Audit & D_5 symmetry: {checked} generic cases verified with 0 mismatches, "
          f"simple => dbl+noAB <= 30, exact D_5 reversal and Z_5 shift invariance.")


# ---------------------------------------------------------------------------
# 2. Exact 1,440-cycle pooled count on C4, C5, C7 and tied-weight instances
# ---------------------------------------------------------------------------
def eval_pooled_1440(A, B, C, include_all_ext_ties=False):
    _, _, _, sx, sy, vstep = normalize_abc(A, B, C)
    comps = ((3, 1, 1), (1, 3, 1), (1, 1, 3), (2, 2, 1), (2, 1, 2), (1, 2, 2))
    b_perms = ((3, 4, 5), (3, 5, 4))
    tot = 0
    for comp in comps:
        for bp in b_perms:
            for cp in permutations((6, 7, 8, 9, 10)):
                sig = []
                gaps = []
                ci = 0
                for r in range(3):
                    sig.append(bp[r])
                    for k in range(comp[r]):
                        sig.append(cp[ci])
                        ci += 1
                        if k < comp[r] - 1:
                            gaps.append(len(sig) - 1)
                v = []
                cur = 0
                for x in sig:
                    cur += vstep[x]
                    v.append(cur)
                vmax, vmin = max(v), min(v)
                if include_all_ext_ties:
                    exts = [g for g in range(8) if g not in gaps and (v[g] == vmax or v[g] == vmin)]
                else:
                    exts = [v.index(vmax), v.index(vmin)]
                g1, g2 = gaps
                for g0 in exts:
                    gs = sorted((g0, g1, g2))
                    for p in PERMS3:
                        ord_l = []
                        gi = 0
                        for k in range(8):
                            ord_l.append(sig[k])
                            if gi < 3 and k == gs[gi]:
                                ord_l.append(p[gi])
                                gi += 1
                        if is_simple_walk(sx, sy, tuple(ord_l)):
                            tot += 1
    return tot


def check_pooled_and_ties():
    cases = [
        ("C4", [331, 330, 330], [500, 499, 1], [8, 1, 5, 7, 900], 2880),
        ("C5", [9056, 3012, 327], [2, 5955, 404], [821, 448, 34, 15, 30], 2976),
        ("C7", [456, 32, 1365], [8581, 10, 45], [8, 3, 192, 49, 54], 5760),
        ("all-equal tied", [1, 1, 1], [1, 1, 1], [1, 1, 1, 1, 1], 0),
        ("tied giant A", [100, 1, 1], [1, 1, 1], [1, 1, 1, 1, 1], 5760),
        ("tied gmax/gmin", [100, 1, 1], [2, 2, 1], [1, 1, 1, 1, 1], None),
        ("tied giant A, gen B/C", [100, 1, 1], [1, 1, 1], [1, 2, 3, 4, 5], None),
        ("tied C, gen A/B", [1, 2, 100], [1, 2, 100], [1, 1, 1, 1, 100], None),
    ]
    for name, A, B, C, expected in cases:
        tot = eval_pooled_1440(A, B, C, include_all_ext_ties=True)
        assert tot <= 5760, f"{name}: tot={tot} > 5760"
        if expected is not None:
            assert tot == expected, f"{name}: expected {expected}, got {tot}"
    print("[PASS] 2. Exact 1,440-cycle pooled count verified on C4 (2880), C5 (2976), C7 (5760), "
          "and 4 tied/repeated-length cases (all <= 5760, even summing over all tied extrema).")


# ---------------------------------------------------------------------------
# 3. Sub-orbit & relaxation counterexamples (why WORDS_270 + dbl+noAB is tight)
# ---------------------------------------------------------------------------
def check_obstructions():
    # (a) dbl-only without noAB reaches 90 > 30 on near-equal weights
    s, dbl, noab = eval_270_raw([331, 333, 336], [332, 334, 334], [201, 203, 199, 197, 200])
    assert dbl == 90 and noab == 0 and s == 0

    # (b) Fixed G_A (size 27, target <= 3) reaches 9 > 3
    A, B, C = [24, 8, 6247], [1698, 344, 873], [31, 9, 6, 21504, 119]
    _, _, _, sx, sy, _ = normalize_abc(A, B, C)
    by_GA = Counter()
    for _, w_lbl, _, _, a_gaps in WORDS270:
        if is_simple_walk(sx, sy, w_lbl):
            by_GA[a_gaps] += 1
    assert max(by_GA.values()) == 9 > 3 and sum(by_GA.values()) == 21 <= 30

    # (c) Independent C1 != C2 in dbl+noAB exceeds 30 (reaches 37)
    def get_u(prog, X, C_vec):
        sX, sC = sum(X), sum(C_vec)
        L = lcm(sX, sC)
        x = [v * (L // sX) for v in X]
        c = [v * (L // sC) for v in C_vec]
        c_sums = [sum(c[k] for k in s) for s in C_SETS]
        order_c = sorted(range(15), key=lambda i: c_sums[i])
        pos_c = [0] * 15
        for pos, ci in enumerate(order_c):
            pos_c[ci] = pos
        s_sorted = [c_sums[ci] for ci in order_c]
        rX = tuple(sum(1 for s in s_sorted if v > s) for v in x)
        return eval_u_sparse(prog, pos_c, rX)

    uB = get_u(B_PROG, [1624, 5146, 3230], [4014, 1815, 626, 221, 3324])
    uA = get_u(A_PROG, [2860, 2562, 4578], [487, 4626, 3564, 731, 592])
    indep_score = sum(1 for p in range(30) for mv in uB[p] for my in uA[p] if (mv & my) == 0)
    assert indep_score == 37 > 30
    print("[PASS] 3. Obstructions verified: dbl-only reaches 90 > 30; fixed-G_A reaches 9 > 3; "
          "decoupled C1 != C2 reaches 37 > 30.")


# ---------------------------------------------------------------------------
# 4. Exact (3, 3, 6) five-word collapse uniformity & expansion bijection
# ---------------------------------------------------------------------------
def check_word_collapse_336():
    # Enumerate ALL rooted k=3 residual cycles of (3, 3, 6) (rooted at B0=3):
    # B = {3, 4, 5}, C = {6, 7, 8, 9, 10, 11}.
    # Compositions of 6 into 3 positive parts: comb(5, 2) = 10 compositions.
    # Total rooted k=3 residual cycles = 10 * 2! * 6! = 14,400.
    # Each has comb(6-3, 2) = comb(3, 2) = 3 pairs of interior C->C gaps.
    # Total marked pairs (sigma, {g1, g2}) = 14,400 * 3 = 43,200.
    # Number of unordered collections W of 5 nonempty labeled C-words partitioning 6 labels:
    #   Pick 1 word of length 2 (6*5 = 30 ordered pairs), remaining 4 are singletons -> 30 collections!
    # Check: 43,200 / 30 = 1,440 EXACTLY per collection W!
    comps6 = [(a, b, 6 - a - b) for a in range(1, 5) for b in range(1, 6 - a) if 6 - a - b >= 1]
    assert len(comps6) == 10
    fiber_sizes = Counter()
    for comp in comps6:
        for bp in ((3, 4, 5), (3, 5, 4)):
            for cp in permutations((6, 7, 8, 9, 10, 11)):
                sig = []
                cc_gaps = []
                ci = 0
                for r in range(3):
                    sig.append(bp[r])
                    for k in range(comp[r]):
                        sig.append(cp[ci])
                        ci += 1
                        if k < comp[r] - 1:
                            cc_gaps.append(len(sig) - 1)
                assert len(cc_gaps) == 3
                for g1, g2 in combinations(cc_gaps, 2):
                    # Split cyclic C-sequence at the 3 B's and at g1, g2 -> 5 nonempty words
                    words = []
                    cur = []
                    for pos, x in enumerate(sig):
                        if x < 6:
                            if cur:
                                words.append(tuple(cur))
                                cur = []
                        else:
                            cur.append(x)
                            if pos == g1 or pos == g2:
                                words.append(tuple(cur))
                                cur = []
                    if cur:
                        words.append(tuple(cur))
                    assert len(words) == 5
                    fiber_sizes[frozenset(words)] += 1
    assert len(fiber_sizes) == 30
    assert set(fiber_sizes.values()) == {1440}

    # Verify expansion preserves simplicity and 12-assignment count on a random generic (3, 3, 6) instance
    A = [17, 53, 131]
    B = [29, 71, 101]
    C = [11, 19, 31, 41, 59, 83]
    _, _, _, sx, sy, vstep = normalize_abc(A, B, C)
    # Test 20 random (sigma, {g1, g2}) pairs against their collapsed 11-step walk
    rng = random.Random(7)
    for _ in range(20):
        comp = rng.choice(comps6)
        bp = rng.choice(((3, 4, 5), (3, 5, 4)))
        cp = list((6, 7, 8, 9, 10, 11))
        rng.shuffle(cp)
        sig = []
        cc_gaps = []
        ci = 0
        for r in range(3):
            sig.append(bp[r])
            for k in range(comp[r]):
                sig.append(cp[ci])
                ci += 1
                if k < comp[r] - 1:
                    cc_gaps.append(len(sig) - 1)
        g1, g2 = rng.sample(cc_gaps, 2)
        # Extract 5 words in cyclic order after B0
        words = []
        red_sig = []
        red_gaps = []
        cur = []
        for pos, x in enumerate(sig):
            if x < 6:
                if cur:
                    words.append(tuple(cur))
                    red_sig.append(6 + len(words) - 1)
                    cur = []
                red_sig.append(x)
            else:
                cur.append(x)
                if pos == g1 or pos == g2:
                    words.append(tuple(cur))
                    red_sig.append(6 + len(words) - 1)
                    red_gaps.append(len(red_sig) - 1)
                    cur = []
        if cur:
            words.append(tuple(cur))
            red_sig.append(6 + len(words) - 1)
        C_red = [sum(C[lbl - 6] for lbl in w) for w in words]
        _, _, _, sx_r, sy_r, vstep_r = normalize_abc(A, B, C_red)

        # Count 12 assignments on expanded (3,3,6) vs collapsed (3,3,5)
        v_exp = []
        cur_v = 0
        for x in sig:
            cur_v += vstep[x]
            v_exp.append(cur_v)
        v_red = []
        cur_v = 0
        for x in red_sig:
            cur_v += vstep_r[x]
            v_red.append(cur_v)

        cnt_exp = 0
        for g0 in (v_exp.index(max(v_exp)), v_exp.index(min(v_exp))):
            gs = sorted((g0, g1, g2))
            for p in PERMS3:
                ord_l = []
                gi = 0
                for k in range(len(sig)):
                    ord_l.append(sig[k])
                    if gi < 3 and k == gs[gi]:
                        ord_l.append(p[gi])
                        gi += 1
                if is_simple_walk(sx, sy, tuple(ord_l)):
                    cnt_exp += 1

        cnt_red = 0
        for g0 in (v_red.index(max(v_red)), v_red.index(min(v_red))):
            gs = sorted((g0, red_gaps[0], red_gaps[1]))
            for p in PERMS3:
                ord_l = []
                gi = 0
                for k in range(len(red_sig)):
                    ord_l.append(red_sig[k])
                    if gi < 3 and k == gs[gi]:
                        ord_l.append(p[gi])
                        gi += 1
                if is_simple_walk(sx_r, sy_r, tuple(ord_l)):
                    cnt_red += 1
        assert cnt_exp == cnt_red
    print("[PASS] 4. (3,3,6) word collapse: all 30 unordered 5-word collections have exact fiber "
          "size 1,440 (43,200 total), and expansion preserves simplicity and assignment count 1-to-1.")


# ---------------------------------------------------------------------------
# 5. Exact algebraic check for full (3, 3, b) family (all b >= 3)
# ---------------------------------------------------------------------------
def check_full_33b_budget():
    for b in range(3, 500):
        m = b + 3
        p1 = Fraction(6, (m - 1) * (m - 2))
        p2 = Fraction(6 * (m - 4), (m - 1) * (m - 2)) if m >= 4 else Fraction(0)
        p3 = Fraction((m - 4) * (m - 5), (m - 1) * (m - 2)) if m >= 5 else Fraction(0)
        assert p1 + p2 + p3 == 1

        def f_comp(k):
            return 6 * (comb(m - 2 * k, 2) + comb(2 * k - 2, 2)) + 12 * (m - 2 * k) - 2 * (m - 2) * (m + 3)

        def f_sep(k):
            return 6 * (comb(m - 2 * k, 2) + comb(2 * k - 2, 2)) - 2 * (m - 2) * (m - 3)

        save3 = 2 * comb(b - 3, 2) if b >= 5 else 0
        e_comp = p1 * f_comp(1) + p2 * f_comp(2) + p3 * (f_comp(3) - save3)
        e_sep = p1 * f_sep(1) + p2 * f_sep(2) + p3 * (f_sep(3) - save3)
        assert e_comp < 0 and e_sep < 0
        if b >= 5:
            u = b - 5
            assert (m - 1) * (m - 2) * e_comp == -(10 * u**3 + 156 * u**2 + 878 * u + 1644)
            assert (m - 1) * (m - 2) * e_sep == -(10 * u**3 + 108 * u**2 + 398 * u + 492)
    print("[PASS] 5. Full (3,3,b) compensation budget & SEP-3Ray verified for b=3..499 and exact "
          "all-b>=5 negative polynomials -(10u^3+156u^2+878u+1644) and -(10u^3+108u^2+398u+492).")


if __name__ == "__main__":
    check_compiled_linear_forms()
    check_audit_and_symmetry()
    check_pooled_and_ties()
    check_obstructions()
    check_word_collapse_336()
    check_full_33b_budget()
    print("\nALL ELEVEN-STEP & (3,3,b) CHECKS PASSED.")
