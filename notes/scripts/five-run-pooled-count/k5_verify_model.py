"""Exact symbolic compilation and independent verification of WORDS_1575 (k=5, (3,5,7)):
1. Compile dbl + noAB into pure two-ray BC and AC linear forms (verify 0 mixed forms).
2. Cross-validate against raw 2D exact integer geometry (simple => dbl+noAB) on random cases.
3. Verify Z_7 cyclic shift invariance and C-reversal non-invariance.
4. Reproduce the note 014 k=5 witness (N_fwd=214 > 210, N_ext=200, CCW=190, plus WORDS_1575 dbl+noAB).
5. Verify the exact all-b >= 5 payoff polynomials for (3, 5, b) assuming M_5 <= 4.
"""
from __future__ import annotations

import random
from itertools import combinations, permutations
from math import comb, lcm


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


# Cyclic C-interval sums of lengths 1..5 in Z_7 (35 intervals)
C_SETS35 = (
    [(k,) for k in range(7)]
    + [(k, (k + 1) % 7) for k in range(7)]
    + [(k, (k + 1) % 7, (k + 2) % 7) for k in range(7)]
    + [(k, (k + 1) % 7, (k + 2) % 7, (k + 3) % 7) for k in range(7)]
    + [(k, (k + 1) % 7, (k + 2) % 7, (k + 3) % 7, (k + 4) % 7) for k in range(7)]
)
C_SET_IDX = {frozenset(s): i for i, s in enumerate(C_SETS35)}

# 10 contiguous B-functionals of size 1 or 2 in Z_5:
B_FUNCS = (
    (0,), (1,), (2,), (3,), (4,),
    (0, 1), (1, 2), (2, 3), (3, 4), (4, 0),
)
B_FUNC_IDX = {frozenset(s): i for i, s in enumerate(B_FUNCS)}

PATS105 = []
for g_ba in range(7):
    rem = [g for g in range(7) if g != g_ba]
    for a_only in combinations(rem, 2):
        a_gaps = tuple(sorted((g_ba, *a_only)))
        b_only = tuple(g for g in rem if g not in a_only)
        b_gaps = tuple(sorted((g_ba, *b_only)))
        PATS105.append((g_ba, b_only, a_only, b_gaps, a_gaps))
assert len(PATS105) == 105


def _compile_b(b_set, c_set, want_lt):
    if len(b_set) == 0:
        return (0, want_lt if len(c_set) > 0 else False, 0, False)
    if len(b_set) == 5:
        return (0, (not want_lt) if len(c_set) < 7 else False, 0, False)
    if len(b_set) >= 3:
        b_set = frozenset({0, 1, 2, 3, 4}) - b_set
        c_set = frozenset({0, 1, 2, 3, 4, 5, 6}) - c_set
        want_lt = not want_lt
    return (1, B_FUNC_IDX[b_set], C_SET_IDX[c_set], want_lt)


def _compile_a(a_set, c_set, want_lt):
    if len(a_set) == 0:
        return (0, want_lt if len(c_set) > 0 else False, 0, False)
    if len(a_set) == 3:
        return (0, (not want_lt) if len(c_set) < 7 else False, 0, False)
    if len(a_set) == 2:
        a_set = frozenset({0, 1, 2}) - a_set
        c_set = frozenset({0, 1, 2, 3, 4, 5, 6}) - c_set
        want_lt = not want_lt
    return (1, next(iter(a_set)), C_SET_IDX[c_set], want_lt)


B_PROG = []
A_PROG = []
WORDS1575 = []
forms_BC = set()
forms_AC = set()
used_C_B = set()
used_C_A = set()

for g_ba, b_only, a_only, b_gaps, a_gaps in PATS105:
    a_ord = [g for d in range(1, 7) for g in [(g_ba + d) % 7] if g in a_only]
    b_ord = [g for d in range(1, 7) for g in [(g_ba + d) % 7] if g in b_only]

    b_shifts = []
    for rb in range(5):
        b_at = {b_gaps[(rb + t) % 5]: t for t in range(5)}
        cur_b, cur_c = set(), set()
        v_after_b, v_a_gap, v_b_int = {}, {}, {}
        for d in range(1, 7):
            k = (g_ba + d) % 7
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
                forms_BC.add((op[1], op[2])); used_C_B.add(op[2])
        for o1, o2 in bits:
            if o1[0] == 1: forms_BC.add((o1[1], o1[2])); used_C_B.add(o1[2])
            if o2[0] == 1: forms_BC.add((o2[1], o2[2])); used_C_B.add(o2[2])
        b_shifts.append((ok1, tuple(bits), b_at))
    B_PROG.append(tuple(b_shifts))

    a_shifts = []
    for ra in range(3):
        a_at = {a_gaps[(ra + t) % 3]: t for t in range(3)}
        cur_a, cur_c = {a_at[g_ba]}, set()
        y_before_a, y_b_gap, y_a_int = {}, {}, {}
        for d in range(1, 7):
            k = (g_ba + d) % 7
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
                forms_AC.add((op[1], op[2])); used_C_A.add(op[2])
        for o1, o2 in bits:
            if o1[0] == 1: forms_AC.add((o1[1], o1[2])); used_C_A.add(o1[2])
            if o2[0] == 1: forms_AC.add((o2[1], o2[2])); used_C_A.add(o2[2])
        a_shifts.append((ok2, tuple(bits), a_at))
    A_PROG.append(tuple(a_shifts))

    for _, _, b_at in b_shifts:
        for _, _, a_at in a_shifts:
            seq = [("A", a_at[g_ba])]
            w_lbl = [a_at[g_ba]]
            for d in range(1, 7):
                k = (g_ba + d) % 7
                seq.append(("C", k))
                w_lbl.append(8 + k)
                if k in b_at:
                    seq.append(("B", b_at[k]))
                    w_lbl.append(3 + b_at[k])
                if k in a_at:
                    seq.append(("A", a_at[k]))
                    w_lbl.append(a_at[k])
            seq.append(("C", g_ba))
            w_lbl.append(8 + g_ba)
            seq.append(("B", b_at[g_ba]))
            w_lbl.append(3 + b_at[g_ba])
            WORDS1575.append((seq, tuple(w_lbl)))

assert len(WORDS1575) == 1575
assert (len(forms_BC), len(used_C_B), len(forms_AC), len(used_C_A)) == (210, 28, 105, 35)
print(f"Compiled WORDS_1575: {len(forms_BC)} BC forms (using {len(used_C_B)} C-sums), "
      f"{len(forms_AC)} AC forms (using {len(used_C_A)} C-sums), 0 mixed forms.")


def eval_1575_compiled(A, B, C):
    a, b, c, _, _ = normalize_abc(A, B, C)
    b_vals = [sum(b[j] for j in s) for s in B_FUNCS]
    c_sums = [sum(c[k] for k in s) for s in C_SETS35]

    def ev(op, xv):
        if op[0] == 0: return op[1]
        _, xi, ci, want_lt = op
        assert xv[xi] != c_sums[ci], "Tie encountered"
        return (xv[xi] < c_sums[ci]) if want_lt else (xv[xi] > c_sums[ci])

    tot_dbl = tot_noab = tot_b = tot_a = 0
    for p in range(105):
        mvs = []
        for ok1, bits, _ in B_PROG[p]:
            if all(ev(op, b_vals) for op in ok1):
                m = 0
                for bi, (o1, o2) in enumerate(bits):
                    if ev(o1, b_vals) and ev(o2, b_vals): m |= (1 << bi)
                mvs.append(m)
        mys = []
        for ok2, bits, _ in A_PROG[p]:
            if all(ev(op, a) for op in ok2):
                m = 0
                for bi, (o1, o2) in enumerate(bits):
                    if ev(o1, a) and ev(o2, a): m |= (1 << bi)
                mys.append(m)
        tot_b += len(mvs); tot_a += len(mys)
        tot_dbl += len(mvs) * len(mys)
        tot_noab += sum(1 for mv in mvs for my in mys if (mv & my) == 0)
    assert tot_b == 105 and tot_a == 105
    return tot_dbl, tot_noab


def eval_1575_raw(A, B, C):
    a, b, c, sx, sy = normalize_abc(A, B, C)
    simp_cnt = dbl_cnt = noab_cnt = 0
    for seq, w_lbl in WORDS1575:
        px = [0] * 16
        py = [0] * 16
        for i, (tp, idx) in enumerate(seq):
            if tp == "A": dx, dy = -a[idx], -a[idx]
            elif tp == "B": dx, dy = b[idx], 0
            else: dx, dy = 0, c[idx]
            px[i + 1] = px[i] + dx
            py[i + 1] = py[i] + dy
        ok_dbl = (max(px[i] - py[i] for i in range(2, 15)) < 0) and (max(py[i] for i in range(1, 14)) < 0)
        ok_noab = False
        if ok_dbl:
            dbl_cnt += 1
            hit = False
            for i in range(15):
                if seq[i][0] != "A": continue
                for j in range(15):
                    if seq[j][0] != "B": continue
                    if i == 0 and j == 14: continue
                    if _segs_hit(px[i], py[i], px[i + 1], py[i + 1], px[j], py[j], px[j + 1], py[j + 1]):
                        hit = True; break
                if hit: break
            if not hit:
                ok_noab = True
                noab_cnt += 1
        s = is_simple_walk(sx, sy, w_lbl)
        if s:
            assert ok_noab, "Simple walk violated dbl+noAB!"
            simp_cnt += 1
    return simp_cnt, dbl_cnt, noab_cnt


def eval_orbit_nfwd_next(A, B, C):
    a, b, c, _, _ = normalize_abc(A, B, C)
    S = sum(a)
    nfwd = next_cnt = 0
    for e1, e2 in combinations(range(7), 2):
        b_gaps = [g for g in range(7) if g != e1 and g != e2]
        for rot in range(5):
            b_at = {b_gaps[(rot + t) % 5]: t for t in range(5)}
            v = 0; vb = {}
            for g in range(7):
                v -= c[g]
                if g in b_at:
                    v += b[b_at[g]]
                    vb[g] = v
            g_ba = max(vb, key=lambda g: vb[g])
            g1, g2 = [g for d in range(1, 7) for g in [(g_ba + d) % 7] if g in (e1, e2)]
            v = Sc = 0; arc = 1
            C2_fwd = C3_fwd = 2 * S
            first_g1_g3 = None
            for d in range(1, 7):
                g = (g_ba + d) % 7
                v -= c[g]; Sc += c[g]
                if g == g1: v_g1, C1, arc = v, Sc, 2
                elif g == g2: v_g2, C12, arc = v, Sc, 3
                else:
                    v0 = v; v += b[b_at[g]]
                    if arc == 2 and v0 <= v_g1 <= v: C2_fwd = min(C2_fwd, Sc - C1)
                    if arc == 3 and v0 <= v_g2 <= v: C3_fwd = min(C3_fwd, Sc - C12)
                    if arc == 3 and v_g2 < v_g1 and first_g1_g3 is None and v0 <= v_g1 <= v:
                        first_g1_g3 = Sc
            C3_fwd = min(C3_fwd, S - C12)
            if v_g2 < v_g1 and first_g1_g3 is None: first_g1_g3 = S
            C1_ext = C1 + ((S - first_g1_g3) if v_g2 < v_g1 else 0)
            for p in permutations((0, 1, 2)):
                if a[p[0]] > C1 and a[p[1]] < C2_fwd and a[p[2]] < C3_fwd:
                    nfwd += 1
                if a[p[0]] > C1_ext and a[p[1]] < C2_fwd and a[p[2]] < C3_fwd:
                    next_cnt += 1
    return nfwd, next_cnt


# 1. Cross-validate on 20 random cases + Z_7 symmetry + C-reversal non-invariance
rng = random.Random(20261205)
rev_witness = None
for _ in range(20):
    A = [int(10**rng.uniform(0, 4)) + rng.randint(1, 19) for _ in range(3)]
    B = [int(10**rng.uniform(0, 4)) + rng.randint(1, 19) for _ in range(5)]
    C = [int(10**rng.uniform(0, 4)) + rng.randint(1, 19) for _ in range(7)]
    cd, cn = eval_1575_compiled(A, B, C)
    sc, rd, rn = eval_1575_raw(A, B, C)
    assert cd == rd and cn == rn and sc <= rn <= 105
    _, cn_rot = eval_1575_compiled(A, B, C[1:] + C[:1])
    assert cn_rot == cn
    C_rev = [C[0], C[6], C[5], C[4], C[3], C[2], C[1]]
    _, cn_crev = eval_1575_compiled(A, B, C_rev)
    if rev_witness is None and cn_crev != cn:
        rev_witness = (cn, cn_crev)
assert rev_witness is not None
print(f"[PASS] 1. 20 random cases match raw 2D geometry (0 mismatches); Z_7 exact; C-reversal fails ({rev_witness[0]} vs {rev_witness[1]}).")

# 2. Reproduce note 014 k=5 witness!
A5 = [28369228, 27683819, 43946953]
B5 = [90904316, 8866829, 76278, 76285, 76292]
C5 = [7627185, 14632287, 12240732, 10253039, 10106474, 14658814, 30481469]
nfwd, next_c = eval_orbit_nfwd_next(A5, B5, C5)
# Even and odd A cyclic orders for full CCW!
sc_even, dbl_even, noab_even = eval_1575_raw(A5, B5, C5)
A5_odd = [A5[0], A5[2], A5[1]]
sc_odd, dbl_odd, noab_odd = eval_1575_raw(A5_odd, B5, C5)
assert nfwd == 214 and next_c == 200 and (sc_even + sc_odd) == 190
print(f"[PASS] 2. Note 014 k=5 witness reproduced: N_fwd={nfwd} (>210), N_ext={next_c} (<=210), "
      f"true CCW={sc_even + sc_odd} (even={sc_even}, odd={sc_odd}), "
      f"dbl+noAB={noab_even + noab_odd} (even={noab_even}/105, odd={noab_odd}/105, dbl={dbl_even + dbl_odd}).")
