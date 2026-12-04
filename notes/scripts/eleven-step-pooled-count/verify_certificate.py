"""Pure-Python, zero-float, zero-dependency exact verifier for cert_542.json.

Verifies with 100% exact integer arithmetic that:
1. The BSP tree partitions 100% of generic points in the D_5 fundamental domain
   P_0 = {c in R^5 : c_i > 0, c_0 > c_1,c_2,c_3,c_4, c_1 > c_4} into 542 leaves.
2. At every leaf, the 15 cyclic C-interval sums I_15(c) are strictly ordered by `ord`,
   certified by 14 exact nonnegative integer Farkas identities.
3. Every excluded rank triple (r_0 <= r_1 <= r_2) is certified infeasible on the leaf
   by an exact nonnegative integer Farkas identity (either directly or by monotonicity
   from a certified minimal L <= 0 or maximal U <= 0 triple).
4. Across ALL remaining (possibly feasible) pairs (r_B, r_A) at every leaf, the exact
   integer count of words in WORDS_270 passing `dbl + noAB` is AT MOST 30.

Run:
    python3 verify_certificate.py [path/to/cert_542.json]
"""
from __future__ import annotations

import gzip
import json
import sys
import time
from itertools import combinations, permutations
from pathlib import Path

# ---------------------------------------------------------------------------
# 1. Independently construct I_15(C), the 45 hyperplanes, and BASE_ROWS
# ---------------------------------------------------------------------------
C_SETS = (
    [(k,) for k in range(5)]
    + [(k, (k + 1) % 5) for k in range(5)]
    + [(k, (k + 1) % 5, (k + 2) % 5) for k in range(5)]
)
C_SET_IDX = {frozenset(s): i for i, s in enumerate(C_SETS)}
C_MAT = tuple(tuple(1 if k in s else 0 for k in range(5)) for s in C_SETS)

_hyps_set = set()
for i in range(15):
    for j in range(i + 1, 15):
        v = [C_MAT[i][k] - C_MAT[j][k] for k in range(5)]
        if all(x >= 0 for x in v) or all(x <= 0 for x in v):
            continue
        for x in v:
            if x != 0:
                if x < 0:
                    v = [-y for y in v]
                break
        _hyps_set.add(tuple(v))
HYPS = tuple(sorted(_hyps_set))
assert len(HYPS) == 45

BASE_ROWS = (
    (1, 0, 0, 0, 0),
    (0, 1, 0, 0, 0),
    (0, 0, 1, 0, 0),
    (0, 0, 0, 1, 0),
    (0, 0, 0, 0, 1),
    (1, -1, 0, 0, 0),
    (1, 0, -1, 0, 0),
    (1, 0, 0, -1, 0),
    (1, 0, 0, 0, -1),
    (0, 1, 0, 0, -1),
)
ZERO5 = (0, 0, 0, 0, 0)
ONES5 = (1, 1, 1, 1, 1)


# ---------------------------------------------------------------------------
# 2. Independently compile the exact two-ray conditions of `dbl + noAB`
# ---------------------------------------------------------------------------
def _compile_cmp(x_set, c_set, want_x_lt_c):
    if len(x_set) == 0:
        return (0, want_x_lt_c if len(c_set) > 0 else False, 0, False)
    if len(x_set) == 3:
        return (0, (not want_x_lt_c) if len(c_set) < 5 else False, 0, False)
    if len(x_set) == 2:
        j = next(iter({0, 1, 2} - x_set))
        cc = frozenset({0, 1, 2, 3, 4} - c_set)
        return (1, j, C_SET_IDX[cc], not want_x_lt_c)
    j = next(iter(x_set))
    return (1, j, C_SET_IDX[c_set], want_x_lt_c)


PATS30 = []
for g_ba in range(5):
    rem = [g for g in range(5) if g != g_ba]
    for b_only in combinations(rem, 2):
        b_gaps = tuple(sorted((g_ba, b_only[0], b_only[1])))
        a_only = tuple(g for g in rem if g not in b_only)
        a_gaps = tuple(sorted((g_ba, a_only[0], a_only[1])))
        PATS30.append((g_ba, b_only, a_only, b_gaps, a_gaps))
assert len(PATS30) == 30

B_PROG = []
A_PROG = []
for g_ba, b_only, a_only, b_gaps, a_gaps in PATS30:
    a_ord = [g for d in range(1, 5) for g in [(g_ba + d) % 5] if g in a_only]
    b_ord = [g for d in range(1, 5) for g in [(g_ba + d) % 5] if g in b_only]

    b_shifts = []
    for rb in range(3):
        b_at = {b_gaps[(rb + t) % 3]: t for t in range(3)}
        cur_b, cur_c = set(), set()
        v_after_b, v_a_gap, v_b_int = {}, {}, {}
        for d in range(1, 5):
            k = (g_ba + d) % 5
            cur_c.add(k)
            if k in b_at:
                b0, c0 = frozenset(cur_b), frozenset(cur_c)
                cur_b.add(b_at[k])
                b1, c1 = frozenset(cur_b), frozenset(cur_c)
                v_b_int[k] = ((b0, c0), (b1, c1))
                v_after_b[k] = (b1, c1)
            else:
                v_a_gap[k] = (frozenset(cur_b), frozenset(cur_c))
        ok1 = tuple(_compile_cmp(v_after_b[k][0], v_after_b[k][1], True) for k in b_only)
        bits = []
        for ag in a_ord:
            ba, ca = v_a_gap[ag]
            for bg in b_ord:
                (b0, c0), (b1, c1) = v_b_int[bg]
                def le_v(bl, cl, br, cr):
                    if bl <= br and cl <= cr:
                        return _compile_cmp(br - bl, cr - cl, False)
                    if br <= bl and cr <= cl:
                        return _compile_cmp(bl - br, cl - cr, True)
                    raise AssertionError("Unexpected mixed form")
                bits.append((le_v(b0, c0, ba, ca), le_v(ba, ca, b1, c1)))
        b_shifts.append((ok1, tuple(bits)))
    B_PROG.append(tuple(b_shifts))

    a_shifts = []
    for ra in range(3):
        a_at = {a_gaps[(ra + t) % 3]: t for t in range(3)}
        cur_a, cur_c = {a_at[g_ba]}, set()
        y_before_a, y_b_gap, y_a_int = {}, {}, {}
        for d in range(1, 5):
            k = (g_ba + d) % 5
            cur_c.add(k)
            if k in a_at:
                a1, c1 = frozenset(cur_a), frozenset(cur_c)
                y_before_a[k] = (a1, c1)
                cur_a.add(a_at[k])
                a0, c0 = frozenset(cur_a), frozenset(cur_c)
                y_a_int[k] = ((a0, c0), (a1, c1))
            else:
                y_b_gap[k] = (frozenset(cur_a), frozenset(cur_c))
        ok2 = tuple(_compile_cmp(y_before_a[k][0], y_before_a[k][1], False) for k in a_only)
        bits = []
        for ag in a_ord:
            (a0, c0), (a1, c1) = y_a_int[ag]
            for bg in b_ord:
                ab, cb = y_b_gap[bg]
                def le_y(al, cl, ar, cr):
                    if al <= ar and cl <= cr:
                        return _compile_cmp(ar - al, cr - cl, True)
                    if ar <= al and cr <= cl:
                        return _compile_cmp(al - ar, cl - cr, False)
                    raise AssertionError("Unexpected mixed form")
                bits.append((le_y(a0, c0, ab, cb), le_y(ab, cb, a1, c1)))
        a_shifts.append((ok2, tuple(bits)))
    A_PROG.append(tuple(a_shifts))


# ---------------------------------------------------------------------------
# 3. Exact integer Farkas check and exact bilinear score evaluation
# ---------------------------------------------------------------------------
def check_farkas(rows, cert, must_include_idx=None):
    assert isinstance(cert, list) and len(cert) > 0, "Empty Farkas certificate"
    s0 = s1 = s2 = s3 = s4 = 0
    seen_req = False
    for idx, coeff in cert:
        assert type(idx) is int and 0 <= idx < len(rows), f"Bad row index {idx}"
        assert type(coeff) is int and coeff > 0, f"Non-positive coeff {coeff}"
        r = rows[idx]
        s0 += coeff * r[0]
        s1 += coeff * r[1]
        s2 += coeff * r[2]
        s3 += coeff * r[3]
        s4 += coeff * r[4]
        if must_include_idx is not None and idx == must_include_idx:
            seen_req = True
    assert (s0, s1, s2, s3, s4) == ZERO5, f"Farkas sum nonzero: {(s0, s1, s2, s3, s4)}"
    if must_include_idx is not None:
        assert seen_req, f"Farkas cert did not use required row {must_include_idx}"


def eval_u_sparse(prog, pos_c, r_triple):
    """Return tuple of 30 tuples of 4-bit masks (sorted) for a given rank triple."""
    out = []
    for p in range(30):
        ms = []
        for ok, bits in prog[p]:
            good = True
            for kind, j, ci, want_lt in ok:
                if kind == 0:
                    if not j:
                        good = False
                        break
                else:
                    if want_lt:
                        if not (r_triple[j] <= pos_c[ci]):
                            good = False
                            break
                    else:
                        if not (r_triple[j] > pos_c[ci]):
                            good = False
                            break
            if not good:
                continue
            m = 0
            for bi, (op1, op2) in enumerate(bits):
                k1, j1, ci1, w1 = op1
                v1 = j1 if k1 == 0 else ((r_triple[j1] <= pos_c[ci1]) if w1 else (r_triple[j1] > pos_c[ci1]))
                if not v1:
                    continue
                k2, j2, ci2, w2 = op2
                v2 = j2 if k2 == 0 else ((r_triple[j2] <= pos_c[ci2]) if w2 else (r_triple[j2] > pos_c[ci2]))
                if v2:
                    m |= (1 << bi)
            ms.append(m)
        ms.sort()
        out.append(tuple(ms))
    return tuple(out)


# Precompute compatibility lookup for 4-bit masks
COMPAT_MASKS = tuple(tuple(m2 for m2 in range(16) if (m1 & m2) == 0) for m1 in range(16))


def max_bilinear_exact(uB_set, uA_set):
    """Exact integer maximum of sum_{p=0}^{29} #{(mv, my) : mv & my == 0} over uB_set x uA_set."""
    # Represent each uB as list of (p, mv) pairs (total length is ALWAYS 30!),
    # and each uA as a flat length-480 count tuple (or dict of nonzero counts)!
    # Even faster: for each uB, pre-aggregate weights w[p*16 + my] = #{mv in uB[p] : mv & my == 0}
    # and represent each uA as a list of (p*16 + my) indices (length ALWAYS 30!).
    # Then score(uB, uA) = sum(w[idx] for idx in uA_indices) — just 30 integer additions!!
    uA_idx_lists = []
    for uA in uA_set:
        idxs = []
        for p in range(30):
            base = p * 16
            for my in uA[p]:
                idxs.append(base + my)
        assert len(idxs) == 30, f"Expected 30 A-entries, got {len(idxs)}"
        uA_idx_lists.append(tuple(idxs))

    best = 0
    for uB in uB_set:
        w = [0] * 480
        cnt_b = 0
        for p in range(30):
            base = p * 16
            for mv in uB[p]:
                cnt_b += 1
                for my in COMPAT_MASKS[mv]:
                    w[base + my] += 1
        assert cnt_b == 30, f"Expected 30 B-entries, got {cnt_b}"
        for idxs in uA_idx_lists:
            s = 0
            for idx in idxs:
                s += w[idx]
            if s > best:
                best = s
    return best


def main():
    if not __debug__:
        raise RuntimeError("Run this verifier without Python's -O flag")
    t0 = time.time()
    bundled = Path(__file__).with_name("cert_542.json.gz")
    cert_path = Path(sys.argv[1]) if len(sys.argv) > 1 else bundled
    if cert_path.suffix == ".gz":
        cert_file = gzip.open(cert_path, "rt", encoding="utf-8")
    else:
        cert_file = cert_path.open(encoding="utf-8")
    with cert_file as f:
        data = json.load(f)

    assert tuple(tuple(h) for h in data["hyps"]) == HYPS, "Hyperplane list mismatch"
    assert tuple(tuple(r) for r in data["base_rows"]) == BASE_ROWS, "Base rows mismatch"

    leaves_verified = 0
    splits_verified = 0
    farkas_verified = 0
    global_max = 0

    def walk(node, rows):
        nonlocal leaves_verified, splits_verified, farkas_verified, global_max
        if node["t"] == "S":
            h_idx = node["h"]
            assert type(h_idx) is int and 0 <= h_idx < 45
            h = HYPS[h_idx]
            neg_h = tuple(-x for x in h)
            splits_verified += 1
            walk(node["p"], rows + [h])
            walk(node["n"], rows + [neg_h])
            return

        assert node["t"] == "L", f"Unknown node type {node['t']}"
        order_c = node["ord"]
        assert sorted(order_c) == list(range(15)), "Invalid order_c"
        oc = node["oc"]
        assert len(oc) == 14

        # 1. Verify all 14 adjacent strict ordering inequalities
        for k in range(14):
            u, v = order_c[k + 1], order_c[k]
            neg_d = tuple(C_MAT[v][j] - C_MAT[u][j] for j in range(5))
            check_farkas(rows + [neg_d], oc[k], must_include_idx=len(rows))
            # Also ensure at least one leaf row has positive weight (since neg_d != 0, this is automatic!)
            farkas_verified += 1

        S_rows = [ZERO5] + [C_MAT[ci] for ci in order_c] + [ONES5]
        pos_c = [0] * 15
        for pos, ci in enumerate(order_c):
            pos_c[ci] = pos

        # 2. Verify minimal L <= 0 certificates
        L_min = []
        for tr, cert in node["lc"]:
            r0, r1, r2 = tr
            assert 0 <= r0 <= r1 <= r2 <= 15
            L = tuple(ONES5[j] - S_rows[r0][j] - S_rows[r1][j] - S_rows[r2][j] for j in range(5))
            check_farkas(rows + [L], cert, must_include_idx=len(rows))
            L_min.append((r0, r1, r2))
            farkas_verified += 1

        # 3. Verify maximal U <= 0 certificates
        U_max = []
        for tr, cert in node["uc"]:
            r0, r1, r2 = tr
            assert 0 <= r0 <= r1 <= r2 <= 15
            U = tuple(S_rows[r0 + 1][j] + S_rows[r1 + 1][j] + S_rows[r2 + 1][j] - ONES5[j] for j in range(5))
            check_farkas(rows + [U], cert, must_include_idx=len(rows))
            U_max.append((r0, r1, r2))
            farkas_verified += 1

        # 4. Verify jointly infeasible (L, U) certificates
        J_set = set()
        for tr, cert in node["jc"]:
            r0, r1, r2 = tr
            assert 0 <= r0 <= r1 <= r2 <= 15
            L = tuple(ONES5[j] - S_rows[r0][j] - S_rows[r1][j] - S_rows[r2][j] for j in range(5))
            U = tuple(S_rows[r0 + 1][j] + S_rows[r1 + 1][j] + S_rows[r2 + 1][j] - ONES5[j] for j in range(5))
            check_farkas(rows + [L, U], cert)
            J_set.add((r0, r1, r2))
            farkas_verified += 1

        # 5. Collect ALL uncertified (possibly feasible) ordered triples
        uB_set = set()
        uA_set = set()
        for r0 in range(16):
            for r1 in range(r0, 16):
                for r2 in range(r1, 16):
                    if any(a <= r0 and b <= r1 and c <= r2 for a, b, c in L_min):
                        continue
                    if any(a >= r0 and b >= r1 and c >= r2 for a, b, c in U_max):
                        continue
                    if (r0, r1, r2) in J_set:
                        continue
                    for perm in set(permutations((r0, r1, r2))):
                        uB_set.add(eval_u_sparse(B_PROG, pos_c, perm))
                        uA_set.add(eval_u_sparse(A_PROG, pos_c, perm))

        cmax = max_bilinear_exact(uB_set, uA_set)
        assert cmax <= 30, f"BOUND VIOLATED at leaf {leaves_verified}: {cmax} > 30"
        if cmax > global_max:
            global_max = cmax
        leaves_verified += 1

    walk(data["tree"], list(BASE_ROWS))
    if cert_path.resolve() == bundled.resolve():
        assert (splits_verified, leaves_verified, farkas_verified, global_max) == (541, 542, 22024, 30)
    dt = time.time() - t0
    print(f"[PASS] Exact zero-float verification complete in {dt:.2f}s:")
    print(f"  BSP splits verified    : {splits_verified} (covers 100% of generic Delta_4 / D_5)")
    print(f"  Leaves verified        : {leaves_verified}")
    print(f"  Exact Farkas certs     : {farkas_verified}")
    print(f"  Global max (dbl+noAB)  : {global_max} <= 30 (exact bound PROVED)")


if __name__ == "__main__":
    main()
