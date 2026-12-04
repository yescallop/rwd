"""Verify the five-run model, payoff, and partial exact certificate."""
from __future__ import annotations

import argparse
import json
import random
import subprocess
import tempfile
import time
from fractions import Fraction
from functools import reduce
from math import comb, gcd
from multiprocessing import Pool
from pathlib import Path

HERE = Path(__file__).resolve().parent
CERT_PATH = HERE / "certificate.json"
C_SRC = HERE / "verify_leaf_k5_exact.c"


def compile_model():
    import k5_verify_model as k5

    lines = ["#ifndef K5_DATA_H\n#define K5_DATA_H\n\n"]
    lines.append("typedef struct { int kind; int xi; int ci; int want_lt; } Op;\n")
    lines.append("typedef struct { Op ok[4]; Op b1[8]; Op b2[8]; } BProgEntry5;\n")
    lines.append("typedef struct { Op ok[2]; Op b1[8]; Op b2[8]; } AProgEntry5;\n\n")
    lines.append("static const int C_MAT35[35][7] = {\n")
    for s in k5.C_SETS35:
        lines.append("  {" + ",".join("1" if k in s else "0" for k in range(7)) + "},\n")
    lines.append("};\n\n")

    def fmt(op):
        if op[0] == 0:
            return f"{{0, {1 if op[1] else 0}, 0, 0}}"
        return f"{{1, {op[1]}, {op[2]}, {1 if op[3] else 0}}}"

    lines.append("static const BProgEntry5 B_PROG5[105][5] = {\n")
    for p in range(105):
        lines.append("  {\n")
        for rb in range(5):
            ok1, bits, _ = k5.B_PROG[p][rb]
            s_ok = ", ".join(fmt(o) for o in ok1)
            s_b1 = ", ".join(fmt(o1) for o1, _ in bits)
            s_b2 = ", ".join(fmt(o2) for _, o2 in bits)
            lines.append(f"    {{{{{s_ok}}}, {{{s_b1}}}, {{{s_b2}}}}},\n")
        lines.append("  },\n")
    lines.append("};\n\n")

    lines.append("static const AProgEntry5 A_PROG5[105][3] = {\n")
    for p in range(105):
        lines.append("  {\n")
        for ra in range(3):
            ok2, bits, _ = k5.A_PROG[p][ra]
            s_ok = ", ".join(fmt(o) for o in ok2)
            s_b1 = ", ".join(fmt(o1) for o1, _ in bits)
            s_b2 = ", ".join(fmt(o2) for _, o2 in bits)
            lines.append(f"    {{{{{s_ok}}}, {{{s_b1}}}, {{{s_b2}}}}},\n")
        lines.append("  },\n")
    lines.append("};\n\n#endif\n")

    # Verify analytic boundary theorem witnesses (Sharpened Dominant-A, Two-Sided & One-Sided Giant-C)
    # Sharpened Dominant-A: a2 < c_(1), a1+a2 < c_(1)+c_(2) with a1 > c_(1)
    d1, n1 = k5.eval_1575_compiled([800, 115, 85], [181, 193, 201, 209, 216], [100, 111, 127, 143, 159, 171, 189])
    assert d1 == 105 and n1 <= 105
    # Two-Sided Giant-C: c0 > 1 - min(a_(1), b_(1)) => dbl = 3k = 15
    d2, n2 = k5.eval_1575_compiled([3100, 3300, 3600], [1800, 1900, 2000, 2100, 2200], [9000, 111, 137, 151, 173, 199, 229])
    assert d2 == 15 and n2 == 15
    # One-Sided Giant-C (A-Floor): c0 > 1 - a_(1), arbitrary B => dbl <= 105
    d3, n3 = k5.eval_1575_compiled([3100, 3400, 3500], [8500, 1200, 91, 103, 106], [7000, 411, 431, 461, 511, 561, 625])
    assert d3 <= 105 and n3 <= 105
    print("[PASS] Exact comparison model and analytic witnesses.")
    return "".join(lines)


def norm_ray(v: tuple[int, ...]) -> tuple[int, ...]:
    g = reduce(gcd, (abs(x) for x in v if x != 0), 0)
    assert g > 0
    return tuple(x // g for x in v)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def integer_rank(rows):
    rows = [list(row) for row in rows]
    rank = 0
    for col in range(7):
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
    # A full-dimensional pointed cone in R^7 has an extreme ray exactly
    # where the active inequalities have rank six.
    extremes = [w for w in sorted(candidates)
                if integer_rank(f for f in new_facets if dot(f, w) == 0) == 6]
    return extremes, new_facets


def verify_tree_rays(cert):
    rays0 = [tuple(1 if k < r else 0 for k in range(7)) for r in range(1, 8)]
    facets0 = [tuple(1 if k == i else (-1 if k == i + 1 else 0) for k in range(7)) for i in range(6)] + [(0, 0, 0, 0, 0, 0, 1)]
    root_cut = (1, -1, -1, -1, -1, -1, -1)
    r_half, f_half = dd_split(rays0, facets0, root_cut)

    leaves = []
    def walk(node, rays, facets, path_ineqs):
        if node.get("leaf"):
            for w in rays:
                assert all(x >= 0 for x in w) and sum(w) > 0
                for ineq in path_ineqs:
                    assert sum(ineq[k] * w[k] for k in range(7)) >= 0
            leaves.append(rays)
            return
        h = tuple(int(x) for x in node["split"])
        nh = tuple(-x for x in h)
        rp, fp = dd_split(rays, facets, h)
        rn, fn = dd_split(rays, facets, nh)
        walk(node["pos"], rp, fp, path_ineqs + [h])
        walk(node["neg"], rn, fn, path_ineqs + [nh])

    walk(cert["tree"], r_half, f_half, list(facets0) + [root_cut])
    assert len(leaves) == 26
    print(f"[PASS] 2. Exact integer double-description verified all {len(leaves)} leaves of C_half = {{c0>1/2, c0>c1>..>c6}}.")
    return leaves


def _run_leaf(args):
    binary, label, rays = args
    inp = f"{len(rays)}\n" + "\n".join(" ".join(map(str, r)) for r in rays) + "\n"
    out = subprocess.run([str(binary)], input=inp, text=True, capture_output=True, check=True)
    sc = int(out.stdout.strip().splitlines()[0].split()[1])
    assert sc <= 105, f"Leaf {label} FAILED with score={sc} > 105!"
    return label, sc


def verify_leaves_c(binary, cert, leaves, sample_n, workers):
    jobs = [(binary, "fixed_C5", [tuple(cert["fixed_c"])])]
    if sample_n is not None and sample_n < len(leaves):
        rng = random.Random(20261205)
        idxs = sorted(rng.sample(range(len(leaves)), sample_n))
        for i in idxs:
            jobs.append((binary, f"C_half_leaf_{i}", leaves[i]))
    else:
        for i, r in enumerate(leaves):
            jobs.append((binary, f"C_half_leaf_{i}", r))

    t0 = time.time()
    max_sc = 0
    with Pool(min(workers, len(jobs))) as pool:
        for lbl, sc in pool.imap_unordered(_run_leaf, jobs):
            if sc > max_sc:
                max_sc = sc
    print(f"[PASS] 3. Exact int64_t leaf verification ({len(jobs)} leaves incl. fixed C5): max_score={max_sc} <= 105 in {time.time()-t0:.1f}s.")


def verify_35b_payoff():
    # Exact check of all-b >= 5 payoff polynomials assuming M_5 <= 4
    assert 105 * 2 * 2 * 17280 == 7257600 == 4 * 1814400
    # Clearing D gives degree at most six, so seven exact values determine each identity.
    for b in range(5, 12):
        m = b + 5
        D = (b + 1) * (b + 2) * (b + 3) * (b + 4)
        probs = [Fraction(24 * 5 * comb(4, k - 1) * comb(b - 1, k - 1), k * D) for k in range(1, 6)]
        assert sum(probs) == 1
        def f_comp(k):
            return 6 * (comb(m - 2 * k, 2) + comb(2 * k - 2, 2)) + 12 * (m - 2 * k) - 2 * (m - 2) * (m + 3)
        def f_sep(k):
            return 6 * (comb(m - 2 * k, 2) + comb(2 * k - 2, 2)) - 2 * (m - 2) * (m - 3)
        save5 = 2 * comb(b - 5, 2) if b >= 7 else 0
        e_comp = sum(probs[k - 1] * (f_comp(k) - (save5 if k == 5 else 0)) for k in range(1, 6))
        e_sep = sum(probs[k - 1] * (f_sep(k) - (save5 if k == 5 else 0)) for k in range(1, 6))
        u = b - 5
        assert D * e_comp == -(12 * u**5 + 480 * u**4 + 6540 * u**3 + 44160 * u**2 + 150408 * u + 201600) < 0
        assert D * e_sep == -(12 * u**5 + 384 * u**4 + 4140 * u**3 + 22080 * u**2 + 62088 * u + 72576) < 0
    print("[PASS] 4. Orbit reduction (105*4*17280 = 7,257,600 = 4*1,814,400) & exact all-b>=5 (3,5,b) payoff polynomials verified.")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--rays-only", action="store_true")
    ap.add_argument("--sample", type=int, default=None)
    ap.add_argument("--jobs", type=int, default=2)
    args = ap.parse_args()
    if args.jobs < 1 or (args.sample is not None and args.sample < 0):
        ap.error("expected positive jobs and a nonnegative sample size")

    header = compile_model()
    cert = json.loads(CERT_PATH.read_text())
    leaves = verify_tree_rays(cert)
    verify_35b_payoff()
    if not args.rays_only:
        with tempfile.TemporaryDirectory(prefix="rwd-five-run-") as scratch:
            build = Path(scratch)
            (build / "k5_data.h").write_text(header)
            binary = build / "verify_leaf"
            subprocess.run([
                "gcc", "-O3", "-march=native", "-I", str(build), str(C_SRC),
                "-o", str(binary),
            ], check=True)
            verify_leaves_c(binary, cert, leaves, args.sample, args.jobs)


if __name__ == "__main__":
    main()
