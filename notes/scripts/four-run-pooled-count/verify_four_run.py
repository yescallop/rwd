"""Self-contained pure-Python exact verification suite for the (3, 4, 6) four-run
pooled count model (WORDS_720), dbl+noAB relaxation, symmetry audit, boundary theorems,
3-threshold obstruction, and full (3, 4, b) payoff polynomials.

Zero external dependencies (Python 3 standard library only, 100% exact integer/rational
arithmetic). Run:
    python3 notes/scripts/four-run-pooled-count/verify_four_run.py
"""
from __future__ import annotations

import random
from fractions import Fraction
from itertools import combinations, permutations
from math import comb, lcm

# ---------------------------------------------------------------------------
# 1. Pure-Python exact integer 2D geometry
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
    return a, b, c, sx, sy


# ---------------------------------------------------------------------------
# 2. Build WORDS_720 and compile exact 108 BC + 72 AC linear forms over I_24(C)
# ---------------------------------------------------------------------------
C_SETS24 = (
    [(k,) for k in range(6)]
    + [(k, (k + 1) % 6) for k in range(6)]
    + [(k, (k + 1) % 6, (k + 2) % 6) for k in range(6)]
    + [(k, (k + 1) % 6, (k + 2) % 6, (k + 3) % 6) for k in range(6)]
)
C_SET_IDX = {frozenset(s): i for i, s in enumerate(C_SETS24)}
B_FUNCS = ((0,), (1,), (2,), (3,), (0, 1), (0, 3))
B_FUNC_IDX = {frozenset(s): i for i, s in enumerate(B_FUNCS)}

PATS60 = []
for g_ba in range(6):
    rem = [g for g in range(6) if g != g_ba]
    for a_only in combinations(rem, 2):
        a_gaps = tuple(sorted((g_ba, *a_only)))
        b_only = tuple(g for g in rem if g not in a_only)
        b_gaps = tuple(sorted((g_ba, *b_only)))
        PATS60.append((g_ba, b_only, a_only, b_gaps, a_gaps))
assert len(PATS60) == 60


def _compile_b(b_set, c_set, want_lt):
    if len(b_set) == 0:
        return (0, want_lt if len(c_set) > 0 else False, 0, False)
    if len(b_set) == 4:
        return (0, (not want_lt) if len(c_set) < 6 else False, 0, False)
    if len(b_set) == 3 or (len(b_set) == 2 and 0 not in b_set):
        b_set = frozenset({0, 1, 2, 3}) - b_set
        c_set = frozenset({0, 1, 2, 3, 4, 5}) - c_set
        want_lt = not want_lt
    return (1, B_FUNC_IDX[b_set], C_SET_IDX[c_set], want_lt)


def _compile_a(a_set, c_set, want_lt):
    if len(a_set) == 0:
        return (0, want_lt if len(c_set) > 0 else False, 0, False)
    if len(a_set) == 3:
        return (0, (not want_lt) if len(c_set) < 6 else False, 0, False)
    if len(a_set) == 2:
        a_set = frozenset({0, 1, 2}) - a_set
        c_set = frozenset({0, 1, 2, 3, 4, 5}) - c_set
        want_lt = not want_lt
    return (1, next(iter(a_set)), C_SET_IDX[c_set], want_lt)


B_PROG = []
A_PROG = []
WORDS720 = []
forms_BC = set()
forms_AC = set()

for g_ba, b_only, a_only, b_gaps, a_gaps in PATS60:
    a_ord = [g for d in range(1, 6) for g in [(g_ba + d) % 6] if g in a_only]
    b_ord = [g for d in range(1, 6) for g in [(g_ba + d) % 6] if g in b_only]

    b_shifts = []
    for rb in range(4):
        b_at = {b_gaps[(rb + t) % 4]: t for t in range(4)}
        cur_b, cur_c = set(), set()
        v_after_b, v_a_gap, v_b_int = {}, {}, {}
        for d in range(1, 6):
            k = (g_ba + d) % 6
            cur_c.add(k)
            if k in b_at:
                b0, c0 = frozenset(cur_b), frozenset(cur_c)
                cur_b.add(b_at[k])
                b1, c1 = frozenset(cur_b), frozenset(cur_c)
                v_b_int[k] = ((b0, c0), (b1, c1))
                v_after_b[k] = (b1, c1)
            else:
                v_a_gap[k] = (frozenset(cur_b), frozenset(cur_c))
        ok1 = tuple(_compile_b(v_after_b[k][0], v_after_b[k][1], True) for k in b_only)
        bits = []
        for ag in a_ord:
            ba, ca = v_a_gap[ag]
            for bg in b_ord:
                (b0, c0), (b1, c1) = v_b_int[bg]
                def le_v(bl, cl, br, cr):
                    if bl <= br and cl <= cr:
                        return _compile_b(br - bl, cr - cl, False)
                    if br <= bl and cr <= cl:
                        return _compile_b(bl - br, cl - cr, True)
                    raise AssertionError("Mixed BC form!")
                bits.append((le_v(b0, c0, ba, ca), le_v(ba, ca, b1, c1)))
        for op in ok1:
            if op[0] == 1:
                forms_BC.add((op[1], op[2]))
        for o1, o2 in bits:
            if o1[0] == 1:
                forms_BC.add((o1[1], o1[2]))
            if o2[0] == 1:
                forms_BC.add((o2[1], o2[2]))
        b_shifts.append((ok1, tuple(bits), b_at))
    B_PROG.append(tuple(b_shifts))

    a_shifts = []
    for ra in range(3):
        a_at = {a_gaps[(ra + t) % 3]: t for t in range(3)}
        cur_a, cur_c = {a_at[g_ba]}, set()
        y_before_a, y_b_gap, y_a_int = {}, {}, {}
        for d in range(1, 6):
            k = (g_ba + d) % 6
            cur_c.add(k)
            if k in a_at:
                a1, c1 = frozenset(cur_a), frozenset(cur_c)
                y_before_a[k] = (a1, c1)
                cur_a.add(a_at[k])
                a0, c0 = frozenset(cur_a), frozenset(cur_c)
                y_a_int[k] = ((a0, c0), (a1, c1))
            else:
                y_b_gap[k] = (frozenset(cur_a), frozenset(cur_c))
        ok2 = tuple(_compile_a(y_before_a[k][0], y_before_a[k][1], False) for k in a_only)
        bits = []
        for ag in a_ord:
            (a0, c0), (a1, c1) = y_a_int[ag]
            for bg in b_ord:
                ab, cb = y_b_gap[bg]
                def le_y(al, cl, ar, cr):
                    if al <= ar and cl <= cr:
                        return _compile_a(ar - al, cr - cl, True)
                    if ar <= al and cr <= cl:
                        return _compile_a(al - ar, cl - cr, False)
                    raise AssertionError("Mixed AC form!")
                bits.append((le_y(a0, c0, ab, cb), le_y(ab, cb, a1, c1)))
        for op in ok2:
            if op[0] == 1:
                forms_AC.add((op[1], op[2]))
        for o1, o2 in bits:
            if o1[0] == 1:
                forms_AC.add((o1[1], o1[2]))
            if o2[0] == 1:
                forms_AC.add((o2[1], o2[2]))
        a_shifts.append((ok2, tuple(bits), a_at))
    A_PROG.append(tuple(a_shifts))

    for _, _, b_at in b_shifts:
        for _, _, a_at in a_shifts:
            seq = [("A", a_at[g_ba])]
            w_lbl = [a_at[g_ba]]
            for d in range(1, 6):
                k = (g_ba + d) % 6
                seq.append(("C", k))
                w_lbl.append(7 + k)
                if k in b_at:
                    seq.append(("B", b_at[k]))
                    w_lbl.append(3 + b_at[k])
                if k in a_at:
                    seq.append(("A", a_at[k]))
                    w_lbl.append(a_at[k])
            seq.append(("C", g_ba))
            w_lbl.append(7 + g_ba)
            seq.append(("B", b_at[g_ba]))
            w_lbl.append(3 + b_at[g_ba])
            WORDS720.append((seq, tuple(w_lbl)))

assert len(WORDS720) == 720
assert len(forms_BC) == 108 and len(forms_AC) == 72


def eval_720_compiled(A, B, C):
    a, b, c, _, _ = normalize_abc(A, B, C)
    b_vals = [sum(b[j] for j in s) for s in B_FUNCS]
    c_sums = [sum(c[k] for k in s) for s in C_SETS24]

    def ev(op, x_vals):
        if op[0] == 0:
            return op[1]
        _, xi, ci, want_lt = op
        assert x_vals[xi] != c_sums[ci], "Non-generic tie encountered"
        return (x_vals[xi] < c_sums[ci]) if want_lt else (x_vals[xi] > c_sums[ci])

    tot_dbl = 0
    tot_noab = 0
    tot_b = 0
    tot_a = 0
    for p in range(60):
        mvs = []
        for ok1, bits, _ in B_PROG[p]:
            if all(ev(op, b_vals) for op in ok1):
                m = 0
                for bi, (o1, o2) in enumerate(bits):
                    if ev(o1, b_vals) and ev(o2, b_vals):
                        m |= (1 << bi)
                mvs.append(m)
        mys = []
        for ok2, bits, _ in A_PROG[p]:
            if all(ev(op, a) for op in ok2):
                m = 0
                for bi, (o1, o2) in enumerate(bits):
                    if ev(o1, a) and ev(o2, a):
                        m |= (1 << bi)
                mys.append(m)
        tot_b += len(mvs)
        tot_a += len(mys)
        tot_dbl += len(mvs) * len(mys)
        tot_noab += sum(1 for mv in mvs for my in mys if (mv & my) == 0)
    assert tot_b == 60 and tot_a == 60
    return tot_dbl, tot_noab


def eval_720_raw(A, B, C):
    a, b, c, sx, sy = normalize_abc(A, B, C)
    simp_cnt = dbl_cnt = noab_cnt = 0
    for seq, w_lbl in WORDS720:
        px = [0] * 14
        py = [0] * 14
        for i, (tp, idx) in enumerate(seq):
            if tp == "A":
                dx, dy = -a[idx], -a[idx]
            elif tp == "B":
                dx, dy = b[idx], 0
            else:
                dx, dy = 0, c[idx]
            px[i + 1] = px[i] + dx
            py[i + 1] = py[i] + dy
        ok_dbl = (max(px[i] - py[i] for i in range(2, 13)) < 0) and (max(py[i] for i in range(1, 12)) < 0)
        ok_noab = False
        if ok_dbl:
            dbl_cnt += 1
            hit = False
            for i in range(13):
                if seq[i][0] != "A":
                    continue
                for j in range(13):
                    if seq[j][0] != "B":
                        continue
                    if i == 0 and j == 12:
                        continue
                    if _segs_hit(px[i], py[i], px[i + 1], py[i + 1], px[j], py[j], px[j + 1], py[j + 1]):
                        hit = True
                        break
                if hit:
                    break
            if not hit:
                ok_noab = True
                noab_cnt += 1
        s = is_simple_walk(sx, sy, w_lbl)
        if s:
            assert ok_noab, "Simple walk violated dbl+noAB!"
            simp_cnt += 1
    return simp_cnt, dbl_cnt, noab_cnt


# ---------------------------------------------------------------------------
# Check 1: Symbolic decoupling, raw 2D audit, and Z_6 vs reversal symmetry
# ---------------------------------------------------------------------------
def check_audit_and_symmetries():
    rng = random.Random(20261204)
    checked = 0
    rev_neq_witness = None
    for _ in range(30):
        A = [int(10 ** rng.uniform(0, 4)) + rng.randint(1, 13) for _ in range(3)]
        B = [int(10 ** rng.uniform(0, 4)) + rng.randint(1, 13) for _ in range(4)]
        C = [int(10 ** rng.uniform(0, 4)) + rng.randint(1, 13) for _ in range(6)]
        try:
            cd, cn = eval_720_compiled(A, B, C)
        except AssertionError:
            continue
        sc, rd, rn = eval_720_raw(A, B, C)
        assert cd == rd and cn == rn and sc <= rn <= 60
        # Exact Z_6 cyclic shift invariance
        _, cn_rot = eval_720_compiled(A, B, C[1:] + C[:1])
        assert cn_rot == cn
        # Check C-reversal non-invariance
        C_rev = [C[0], C[5], C[4], C[3], C[2], C[1]]
        A_rev = [A[0], A[2], A[1]]
        B_rev = [B[0], B[3], B[2], B[1]]
        try:
            _, cn_crev = eval_720_compiled(A, B, C_rev)
            _, cn_abrev = eval_720_compiled(A_rev, B_rev, C_rev)
            if rev_neq_witness is None and cn_crev != cn and cn_abrev != cn:
                rev_neq_witness = (A, B, C, cn, cn_crev, cn_abrev)
        except AssertionError:
            pass
        checked += 1
    assert rev_neq_witness is not None
    print(f"[PASS] 1. Audit & symmetries: 108 BC + 72 AC forms (0 mixed); {checked} cases verified "
          f"with 0 mismatches (simple => dbl+noAB <= 60); Z_6 exact; C-reversal non-invariance "
          f"witnessed ({rev_neq_witness[3]} vs {rev_neq_witness[4]}/{rev_neq_witness[5]}).")


# ---------------------------------------------------------------------------
# Check 2: Exact 3-threshold obstruction vs full dbl+noAB & simplicity
# ---------------------------------------------------------------------------
def check_3thresh_obstruction():
    A = [98075613, 882163064, 19761323]
    B = [128435157, 60527286, 31478580, 779558977]
    C = [370652074, 132725296, 104638526, 98340407, 88600757, 205042940]
    S = sum(A)
    assert S == sum(B) == sum(C) == 10**9

    # Compute 3-threshold (even A) count directly
    tot_3th = 0
    for e1, e2 in combinations(range(6), 2):
        b_gaps = [g for g in range(6) if g != e1 and g != e2]
        for rot in range(4):
            b_at = {b_gaps[(rot + t) % 4]: t for t in range(4)}
            v = 0
            vb = {}
            for g in range(6):
                v -= C[g]
                if g in b_at:
                    v += B[b_at[g]]
                    vb[g] = v
            g_ba = max(vb, key=lambda g: vb[g])
            g1, g2 = [g for d in range(1, 6) for g in [(g_ba + d) % 6] if g in (e1, e2)]
            v = Sc = 0
            arc = 1
            b_info = []
            for d in range(1, 6):
                g = (g_ba + d) % 6
                v -= C[g]
                Sc += C[g]
                if g == g1:
                    v_g1, C1, arc = v, Sc, 2
                elif g == g2:
                    v_g2, C12, arc = v, Sc, 3
                else:
                    v0 = v
                    v += B[b_at[g]]
                    b_info.append((arc, Sc, v0, v))
            Ystar = 2 * S
            Zstar = S - C12
            for arc_b, Sb, vlo, vhi in b_info:
                if vlo <= v_g1 <= vhi:
                    if arc_b == 1:
                        Ystar = min(Ystar, C1 - Sb)
                    elif arc_b == 2:
                        Ystar = min(Ystar, Sb - C1)
                if vlo <= v_g2 <= vhi:
                    if arc_b == 2:
                        Zstar = min(Zstar, C12 - Sb)
                    elif arc_b == 3:
                        Zstar = min(Zstar, Sb - C12)
            for ra in range(3):
                if A[ra] > C1 and A[(ra + 1) % 3] < Ystar and A[(ra + 2) % 3] < Zstar:
                    tot_3th += 1

    sc, rd, rn = eval_720_raw(A, B, C)
    assert tot_3th == 61 > 60
    assert rn == 58 <= 60
    assert sc <= rn <= 60
    print(f"[PASS] 2. 3-threshold obstruction at k=4: 3-thresh(even)={tot_3th} > 60, "
          f"full dbl+noAB(even)={rn} <= 60, simple(even)={sc} <= 60 (dbl={rd}).")


# ---------------------------------------------------------------------------
# Check 3: Dominant-A and Sharpened Fixed-Order Dominant-B Theorems
# ---------------------------------------------------------------------------
def check_boundary_theorems():
    # (a) Dominant-A: a_(2) < c_(1), arbitrary balanced B -> dbl == 60 identically!
    A_dom = [900, 49, 51]     # max smaller A = 51/1000 = 0.051 < c_min = 100/1000 = 0.100
    B_bal = [241, 247, 253, 259]
    C_gen = [100, 121, 143, 179, 211, 246]
    cd, cn = eval_720_compiled(A_dom, B_bal, C_gen)
    assert cd == 60 and cn == 60

    # (b) Sharpened fixed-order Dominant-B: b1 < c_(1), b1+b2 < c_(1)+c_(2), b1+b2+b3 < c_(1)+c_(2)+c_(3)
    #     EVEN THOUGH b2 > c_(1) and b3 > c_(1) (outside Theorem 3 of 013)!
    #     C_gen sorted: [100, 121, 143, 179, 211, 246] -> c_(1)=100, c_(1)+c_(2)=221, c_(1)+c_(2)+c_(3)=364.
    #     Take B = [650, 90, 115, 145]: b1=90<100, b1+b2=205<221, b1+b2+b3=350<364, YET b2=115>100 and b3=145>100!
    A_bal = [311, 337, 352]
    B_sharp = [650, 90, 115, 145]
    cd2, cn2 = eval_720_compiled(A_bal, B_sharp, C_gen)
    assert cd2 == 60 and cn2 <= 60
    print(f"[PASS] 3. Boundary theorems: Dominant-A gives dbl=noAB={cd}; Sharpened Dominant-B "
          f"(with b2,b3 > c_min) gives dbl={cd2}, noAB={cn2} <= 60.")


# ---------------------------------------------------------------------------
# Check 4: Exact all-length payoff on (3, 4, b) for all b >= 4
# ---------------------------------------------------------------------------
def check_34b_payoff():
    for b in range(4, 500):
        m = b + 4
        D = (b + 1) * (b + 2) * (b + 3)
        p1 = Fraction(24, D)
        p2 = Fraction(36 * (b - 1), D)
        p3 = Fraction(12 * (b - 1) * (b - 2), D)
        p4 = Fraction((b - 1) * (b - 2) * (b - 3), D)
        assert p1 + p2 + p3 + p4 == 1

        def f_comp(k):
            return 6 * (comb(m - 2 * k, 2) + comb(2 * k - 2, 2)) + 12 * (m - 2 * k) - 2 * (m - 2) * (m + 3)

        def f_sep(k):
            return 6 * (comb(m - 2 * k, 2) + comb(2 * k - 2, 2)) - 2 * (m - 2) * (m - 3)

        save4 = 2 * comb(b - 4, 2) if b >= 6 else 0
        assert save4 == (b - 4) * (b - 5)
        e_comp = p1 * f_comp(1) + p2 * f_comp(2) + p3 * f_comp(3) + p4 * (f_comp(4) - save4)
        e_sep = p1 * f_sep(1) + p2 * f_sep(2) + p3 * f_sep(3) + p4 * (f_sep(4) - save4)
        u = b - 4
        assert D * e_comp == -(12 * u**4 + 246 * u**3 + 1920 * u**2 + 6858 * u + 8820) < 0
        assert D * e_sep == -(12 * u**4 + 174 * u**3 + 912 * u**2 + 2322 * u + 2340) < 0
    print("[PASS] 4. Full (3,4,b) payoff verified for b=4..499 and exact all-b>=4 negative polynomials "
          "-(12u^4+246u^3+1920u^2+6858u+8820) and -(12u^4+174u^3+912u^2+2322u+2340).")


if __name__ == "__main__":
    check_audit_and_symmetries()
    check_3thresh_obstruction()
    check_boundary_theorems()
    check_34b_payoff()
    print("\nALL FOUR-RUN & (3,4,b) CHECKS PASSED.")
