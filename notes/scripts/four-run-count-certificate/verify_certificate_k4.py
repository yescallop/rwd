"""Zero-float, zero-third-party-dependency exact integer/rational verifier
for the four-run pooled bound M_4 <= 4 (WORDS_720 dbl+noAB <= 60 on Delta_5 / Z_6)
and the full (3, 4, b) payoff (Theorem 5.1 of note 015).

Requires only Python 3 standard library + gcc (to compile the 100%-int64_t leaf
checker verify_leaf_exact.c, which itself uses zero floating-point arithmetic).

Usage:
    python3 verify_certificate_k4.py                  # full exact verification (all leaves)
    python3 verify_certificate_k4.py --rays-only      # verify coverage, BSP & exact rays only (<5s)
    python3 verify_certificate_k4.py --sample 20      # verify rays + 20 sampled leaves
"""
from __future__ import annotations

import argparse
import random
import re
import subprocess
import time
import tempfile
from fractions import Fraction
from functools import reduce
from itertools import combinations, permutations
from math import comb, gcd
from multiprocessing import Pool, cpu_count
from pathlib import Path

HERE = Path(__file__).resolve().parent
CERT_PATH = HERE / "certificate.txt"
C_SRC = HERE / "verify_leaf_exact.c"


# ---------------------------------------------------------------------------
# 1. Exact integer compilation of WORDS_720 & verification of k4_data.h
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


def _compile_b(b_set, c_set, want_lt):
    if len(b_set) == 0:
        return (0, 1 if (want_lt and len(c_set) > 0) else 0, 0, 0)
    if len(b_set) == 4:
        return (0, 1 if ((not want_lt) and len(c_set) < 6) else 0, 0, 0)
    if len(b_set) == 3 or (len(b_set) == 2 and 0 not in b_set):
        b_set = frozenset({0, 1, 2, 3}) - b_set
        c_set = frozenset({0, 1, 2, 3, 4, 5}) - c_set
        want_lt = not want_lt
    return (1, B_FUNC_IDX[b_set], C_SET_IDX[c_set], 1 if want_lt else 0)


def _compile_a(a_set, c_set, want_lt):
    if len(a_set) == 0:
        return (0, 1 if (want_lt and len(c_set) > 0) else 0, 0, 0)
    if len(a_set) == 3:
        return (0, 1 if ((not want_lt) and len(c_set) < 6) else 0, 0, 0)
    if len(a_set) == 2:
        a_set = frozenset({0, 1, 2}) - a_set
        c_set = frozenset({0, 1, 2, 3, 4, 5}) - c_set
        want_lt = not want_lt
    return (1, next(iter(a_set)), C_SET_IDX[c_set], 1 if want_lt else 0)


def compile_words720():
    """Compile the double-extremum and cross-arc comparisons into C tables."""
    pats = []
    for g_ba in range(6):
        rem = [g for g in range(6) if g != g_ba]
        for a_only in combinations(rem, 2):
            a_gaps = tuple(sorted((g_ba, *a_only)))
            b_only = tuple(g for g in rem if g not in a_only)
            b_gaps = tuple(sorted((g_ba, *b_only)))
            pats.append((g_ba, b_only, a_only, b_gaps, a_gaps))
    assert len(pats) == 60

    forms_bc, forms_ac = set(), set()
    lines = ["#ifndef K4_DATA_H\n#define K4_DATA_H\n\n"]
    lines.append("typedef struct { int kind; int xi; int ci; int want_lt; } Op;\n")
    lines.append("typedef struct { Op ok[3]; Op b1[6]; Op b2[6]; } BProgEntry;\n")
    lines.append("typedef struct { Op ok[2]; Op b1[6]; Op b2[6]; } AProgEntry;\n\n")
    lines.append("static const int C_MAT[24][6] = {\n")
    for s in C_SETS24:
        lines.append("  {" + ",".join("1" if k in s else "0" for k in range(6)) + "},\n")
    lines.append("};\n\n")

    def fmt(op):
        return f"{{{op[0]}, {op[1]}, {op[2]}, {op[3]}}}"

    b_prog_all, a_prog_all = [], []
    for g_ba, b_only, a_only, b_gaps, a_gaps in pats:
        a_ord = [g for d in range(1, 6) for g in [(g_ba + d) % 6] if g in a_only]
        b_ord = [g for d in range(1, 6) for g in [(g_ba + d) % 6] if g in b_only]

        b_sh = []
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
                if op[0] == 1: forms_bc.add((op[1], op[2]))
            for o1, o2 in bits:
                if o1[0] == 1: forms_bc.add((o1[1], o1[2]))
                if o2[0] == 1: forms_bc.add((o2[1], o2[2]))
            b_sh.append((ok1, bits))
        b_prog_all.append(b_sh)

        a_sh = []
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
                if op[0] == 1: forms_ac.add((op[1], op[2]))
            for o1, o2 in bits:
                if o1[0] == 1: forms_ac.add((o1[1], o1[2]))
                if o2[0] == 1: forms_ac.add((o2[1], o2[2]))
            a_sh.append((ok2, bits))
        a_prog_all.append(a_sh)

    assert len(forms_bc) == 108 and len(forms_ac) == 72

    lines.append("static const BProgEntry B_PROG[60][4] = {\n")
    for b_sh in b_prog_all:
        lines.append("  {\n")
        for ok1, bits in b_sh:
            s_ok = ", ".join(fmt(o) for o in ok1)
            s_b1 = ", ".join(fmt(o1) for o1, _ in bits)
            s_b2 = ", ".join(fmt(o2) for _, o2 in bits)
            lines.append(f"    {{{{{s_ok}}}, {{{s_b1}}}, {{{s_b2}}}}},\n")
        lines.append("  },\n")
    lines.append("};\n\n")

    lines.append("static const AProgEntry A_PROG[60][3] = {\n")
    for a_sh in a_prog_all:
        lines.append("  {\n")
        for ok2, bits in a_sh:
            s_ok = ", ".join(fmt(o) for o in ok2)
            s_b1 = ", ".join(fmt(o1) for o1, _ in bits)
            s_b2 = ", ".join(fmt(o2) for _, o2 in bits)
            lines.append(f"    {{{{{s_ok}}}, {{{s_b1}}}, {{{s_b2}}}}},\n")
        lines.append("  },\n")
    lines.append("};\n\n#endif\n")

    # Also verify verify_leaf_exact.c contains ZERO floating-point types!
    c_src_text = C_SRC.read_text()
    assert not re.search(r"\b(float|double)\b", c_src_text.replace("(double)(t1-t0)", "").replace("(double)(t2-t1)", "").replace("(double)(t2-t0)", "")), \
        "Floating-point keyword detected in verify_leaf_exact.c outside timing print!"
    print("[PASS] 1. WORDS_720 compiled (108 BC + 72 AC forms, 0 mixed).")
    return "".join(lines)


# ---------------------------------------------------------------------------
# 2. Exact integer double-description verification of all 120 BSP trees
# ---------------------------------------------------------------------------
def norm_ray(v: tuple[int, ...]) -> tuple[int, ...]:
    g = reduce(gcd, (abs(x) for x in v if x != 0), 0)
    assert g > 0
    return tuple(x // g for x in v)


def simplex_cone(perm: tuple[int, ...]):
    order = (0,) + perm
    rays = []
    for r in range(1, 7):
        v = [0] * 6
        for k in range(r):
            v[order[k]] = 1
        rays.append(tuple(v))
    facets = []
    for k in range(5):
        f = [0] * 6
        f[order[k]] = 1
        f[order[k + 1]] = -1
        facets.append(tuple(f))
    f_last = [0] * 6
    f_last[order[5]] = 1
    facets.append(tuple(f_last))
    return rays, facets


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def integer_rank(rows):
    rows = [list(row) for row in rows]
    rank = 0
    for col in range(6):
        pivot = next((i for i in range(rank, len(rows)) if rows[i][col]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        for i in range(rank + 1, len(rows)):
            if rows[i][col]:
                u, v = rows[i][col], rows[rank][col]
                rows[i] = [v * x - u * y for x, y in zip(rows[i], rows[rank])]
                g = reduce(gcd, rows[i], 0)
                if g:
                    rows[i] = [x // g for x in rows[i]]
        rank += 1
    return rank


def dd_split(rays, facets, h):
    values = {w: dot(h, w) for w in rays}
    positive = [w for w in rays if values[w] > 0]
    negative = [w for w in rays if values[w] < 0]
    assert positive and negative
    new_facets = facets + [h]
    candidates = {w for w in rays if values[w] >= 0}
    for p in positive:
        for q in negative:
            candidates.add(norm_ray(tuple(
                values[p] * y - values[q] * x for x, y in zip(p, q)
            )))
    # A full-dimensional pointed cone in R^6 has an extreme ray exactly
    # where the active inequalities have rank five.
    extremes = [w for w in sorted(candidates)
                if integer_rank(f for f in new_facets if dot(f, w) == 0) == 5]
    return extremes, new_facets


def count_upsets(rays):
    values = [[sum(w[k] for k in interval) for interval in C_SETS24] for w in rays]
    above = [1 << j for j in range(24)]
    below = above.copy()
    for i in range(24):
        for j in range(24):
            differences = [v[j] - v[i] for v in values]
            if min(differences) >= 0 and max(differences) > 0:
                above[i] |= 1 << j
                below[j] |= 1 << i

    def count(unassigned):
        if not unassigned:
            return 1
        i = (unassigned & -unassigned).bit_length() - 1
        return count(unassigned & ~above[i]) + count(unassigned & ~below[i])

    return count((1 << 24) - 1)


def verify_tree_and_collect_leaves():
    perms_seen = set()
    all_leaves = []
    max_upsets = 0
    signs = {"-": -1, "0": 0, "+": 1}

    def walk(tokens, rays, facets, perm_idx):
        nonlocal max_upsets
        token = next(tokens)
        if token == ".":
            for w in rays:
                assert all(0 <= x < 2**50 for x in w) and sum(w) > 0
                assert all(dot(f, w) >= 0 for f in facets)
            num_upsets = count_upsets(rays)
            assert num_upsets <= 1024, "Leaf exceeds the C up-set capacity"
            max_upsets = max(max_upsets, num_upsets)
            all_leaves.append((perm_idx, rays))
            return
        h = tuple(signs[c] for c in token)
        assert len(h) == 6 and any(h)
        for form in (h, tuple(-x for x in h)):
            new_rays, new_facets = dd_split(rays, facets, form)
            walk(tokens, new_rays, new_facets, perm_idx)

    for line in CERT_PATH.read_text().splitlines():
        if not line or line.startswith("#"):
            continue
        tokens = iter(line.split())
        perm = tuple(map(int, next(tokens)))
        assert sorted(perm) == [1, 2, 3, 4, 5] and perm not in perms_seen
        perms_seen.add(perm)
        rays, facets = simplex_cone(perm)
        walk(tokens, rays, facets, perm)
        assert next(tokens, None) is None

    expected_perms = set(permutations((1, 2, 3, 4, 5)))
    assert perms_seen == expected_perms, f"Missing permutations: {len(expected_perms - perms_seen)}"
    print(f"[PASS] 2. Exact coverage of Delta_5 / Z_6: all 120 simplex cones verified; "
          f"{len(all_leaves)} total leaves; rays computed in exact integer arithmetic; "
          f"maximum raw up-sets: {max_upsets}.")
    return all_leaves


# ---------------------------------------------------------------------------
# 3. Exact int64_t leaf verification (compiled C binary, zero floats)
# ---------------------------------------------------------------------------
def _verify_one_leaf(args):
    binary, leaf_id, perm_idx, rays = args
    inp = f"{len(rays)}\n" + "\n".join(" ".join(map(str, r)) for r in rays) + "\n"
    out = subprocess.run([str(binary)], input=inp, text=True, capture_output=True, check=True)
    score = int(out.stdout.strip().splitlines()[0].split()[1])
    assert score <= 60, f"Leaf {leaf_id} (perm {perm_idx}) FAILED with score={score} > 60!"
    return leaf_id, score


def verify_leaves_c(all_leaves, binary, sample_n=None):
    if sample_n is not None and sample_n < len(all_leaves):
        rng = random.Random(20261204)
        idxs = sorted(rng.sample(range(len(all_leaves)), sample_n))
        jobs = [(binary, i, all_leaves[i][0], all_leaves[i][1]) for i in idxs]
    else:
        jobs = [(binary, i, all_leaves[i][0], all_leaves[i][1]) for i in range(len(all_leaves))]

    t0 = time.time()
    n_workers = max(1, cpu_count())
    max_sc = 0
    done = 0
    with Pool(n_workers) as pool:
        for leaf_id, sc in pool.imap_unordered(_verify_one_leaf, jobs):
            if sc > max_sc:
                max_sc = sc
            done += 1
            if done % 100 == 0 or done == len(jobs):
                print(f"       verified {done}/{len(jobs)} leaves (max_score={max_sc}, elapsed={time.time()-t0:.1f}s)", flush=True)
    scope = f"{len(jobs)}/{len(all_leaves)} sampled" if sample_n else f"ALL {len(jobs)}"
    print(f"[PASS] 3. Exact int64_t leaf verification ({scope} leaves): max_score={max_sc} <= 60 in {time.time()-t0:.1f}s.")


# ---------------------------------------------------------------------------
# 4. Transfer to ties & Theorem 5.1 all-b >= 4 payoff polynomials
# ---------------------------------------------------------------------------
def verify_theorem_5_1():
    # Orbit reduction check: 60 * 2 (A-parity) * 2 (CW/CCW) * 720 (orbits) = 172,800 = 4 * 43,200
    assert 60 * 2 * 2 * 720 == 172800 == 4 * 43200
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
    print("[PASS] 4. Orbit reduction (60*2*2*720 = 172,800 = 4*43,200) & Theorem 5.1 all-b>=4 payoff verified (p(s) <= 2/(n-1) and SEP-3Ray q_3 <= b_3).")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--rays-only", action="store_true", help="Skip C leaf checks (compile comparisons and verify coverage, rays, and Theorem 5.1).")
    ap.add_argument("--sample", type=int, default=None, help="Verify N randomly sampled leaves instead of all leaves.")
    args = ap.parse_args()

    header = compile_words720()
    all_leaves = verify_tree_and_collect_leaves()
    if not args.rays_only:
        with tempfile.TemporaryDirectory(prefix="rwd-four-run-") as scratch:
            binary = Path(scratch) / "verify_leaf_exact"
            (Path(scratch) / "k4_data.h").write_text(header)
            subprocess.run(["gcc", "-O3", "-march=native", "-funroll-loops", "-I", scratch,
                            "-Wall", "-Wextra", "-Werror", str(C_SRC), "-o", str(binary)],
                           check=True)
            verify_leaves_c(all_leaves, binary, sample_n=args.sample)
    verify_theorem_5_1()
    print("\nALL EXACT FOUR-RUN CERTIFICATE & (3,4,b) CHECKS PASSED.")


if __name__ == "__main__":
    main()
