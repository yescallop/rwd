"""Generate an exact integer Farkas certificate proving dbl+noAB <= 30 on all of Delta_4 / D_5.

Uses scipy.optimize.linprog (HiGHS) to discover the 542-chamber BSP tree and infeasible
rank triples, then converts every LP dual into an exact nonnegative integer Farkas
witness using Fraction Gaussian elimination.

The output JSON certificate can be verified with ZERO floating-point arithmetic and
ZERO third-party libraries by verify_certificate.py.
"""
from __future__ import annotations

import json
import time
from fractions import Fraction
from math import gcd, lcm
from functools import reduce
from itertools import combinations, permutations
import numpy as np
from scipy.optimize import linprog

C_SETS = (
    [(k,) for k in range(5)]
    + [(k, (k + 1) % 5) for k in range(5)]
    + [(k, (k + 1) % 5, (k + 2) % 5) for k in range(5)]
)
C_MAT = [[1 if k in s else 0 for k in range(5)] for s in C_SETS]

# 45 nontrivial hyperplanes separating I_15(C)
hyps_set = set()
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
        hyps_set.add(tuple(v))
HYPS = sorted(hyps_set)
assert len(HYPS) == 45

# Base constraints for D_5 fundamental domain:
# rows 0..4: c_k > 0
# rows 5..9: c0>c1, c0>c2, c0>c3, c0>c4, c1>c4
BASE_ROWS = [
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
]


def exact_nullspace_positive(rows_int, approx_weights):
    """Given integer rows M (m x 5) and approximate nonnegative dual weights w >= 0 with w^T M ~ 0,
    find an exact nonzero nonnegative integer vector lam (returned as list of [idx, coeff])
    with sum coeff * M[idx] == (0,0,0,0,0).
    """
    # Select active support sorted by weight descending
    supp = [i for i, w in enumerate(approx_weights) if w > 1e-9]
    if not supp:
        return None
    # Try exact rational nullspace on supp; if dimension > 1, project onto approx_weights or prune
    def try_supp(s):
        k = len(s)
        # Solve sum_{t=0}^{k-1} x_t * M[s[t]][j] = 0 for j = 0..4 (5 x k matrix A)
        A = [[Fraction(rows_int[s[t]][j]) for t in range(k)] for j in range(5)]
        # RREF
        pivots = []
        r = 0
        for c in range(k):
            piv = None
            for i in range(r, 5):
                if A[i][c] != 0:
                    piv = i
                    break
            if piv is None:
                continue
            A[r], A[piv] = A[piv], A[r]
            pv = A[r][c]
            A[r] = [v / pv for v in A[r]]
            for i in range(5):
                if i != r and A[i][c] != 0:
                    f = A[i][c]
                    A[i] = [A[i][j] - f * A[r][j] for j in range(k)]
            pivots.append(c)
            r += 1
        free_cols = [c for c in range(k) if c not in pivots]
        if not free_cols:
            return None
        # If 1 free var, unique up to scale!
        if len(free_cols) == 1:
            fc = free_cols[0]
            sol = [Fraction(0)] * k
            sol[fc] = Fraction(1)
            for row_i, pc in enumerate(pivots):
                sol[pc] = -A[row_i][fc]
            if all(v <= 0 for v in sol):
                sol = [-v for v in sol]
            if all(v >= 0 for v in sol) and any(v > 0 for v in sol):
                # Clear denominators
                den = reduce(lcm, (v.denominator for v in sol), 1)
                ints = [int(v * den) for v in sol]
                g = reduce(gcd, (x for x in ints if x > 0))
                ints = [x // g for x in ints]
                return [[s[t], ints[t]] for t in range(k) if ints[t] > 0]
            return None
        # If multiple free vars, set free vars to rational approximations of approx_weights
        sol = [Fraction(0)] * k
        for fc in free_cols:
            sol[fc] = Fraction(approx_weights[s[fc]]).limit_denominator(1000)
        for row_i, pc in enumerate(pivots):
            sol[pc] = -sum(A[row_i][fc] * sol[fc] for fc in free_cols)
        if all(v >= 0 for v in sol) and any(v > 0 for v in sol):
            den = reduce(lcm, (v.denominator for v in sol), 1)
            ints = [int(v * den) for v in sol]
            g = reduce(gcd, (x for x in ints if x > 0))
            ints = [x // g for x in ints]
            return [[s[t], ints[t]] for t in range(k) if ints[t] > 0]
        return None

    res = try_supp(supp)
    if res is not None:
        return res
    # Fallback: try tightening threshold
    for thr in (1e-7, 1e-6, 1e-5, 1e-4, 1e-3):
        s2 = [i for i, w in enumerate(approx_weights) if w > thr]
        if s2:
            res = try_supp(s2)
            if res is not None:
                return res
    return None


def verify_farkas(rows_int, cert):
    assert cert and all(c > 0 for _, c in cert)
    tot = [0] * 5
    for idx, coeff in cert:
        row = rows_int[idx]
        for j in range(5):
            tot[j] += coeff * row[j]
    assert tot == [0, 0, 0, 0, 0], f"Bad Farkas cert: {tot}"


def test_strict_feasible(rows_int, need_cert=True):
    """Test if M c > 0 has a solution c in R^5 (with sum c = 1).
    Returns (True, c_point) or (False, exact_farkas_cert or None).
    """
    m = len(rows_int)
    A_ub = np.zeros((m, 6), dtype=float)
    for i, r in enumerate(rows_int):
        A_ub[i, :5] = [-float(x) for x in r]
        A_ub[i, 5] = 1.0
    b_ub = np.zeros(m, dtype=float)
    A_eq = np.array([[1.0, 1.0, 1.0, 1.0, 1.0, 0.0]])
    b_eq = np.array([1.0])
    c_obj = np.array([0.0, 0.0, 0.0, 0.0, 0.0, -1.0])
    bounds = [(None, None)] * 5 + [(0.0, 1.0)]
    res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
    if res.success and res.x[5] > 1e-10:
        return True, res.x[:5]
    if not need_cert:
        return False, None
    cert = None
    if res.success and res.ineqlin is not None and res.ineqlin.marginals is not None:
        marg = -res.ineqlin.marginals
        cert = exact_nullspace_positive(rows_int, marg)
    if cert is None:
        # Try explicit Farkas LP: min 0 s.t. M^T y = 0, sum y = 1, y >= 0 (with slight random objective to get basic feasible solution!)
        for seed in range(10):
            rng = np.random.default_rng(seed)
            M_T = np.array(rows_int, dtype=float).T
            A_eq2 = np.vstack([M_T, np.ones((1, m))])
            b_eq2 = np.array([0.0, 0.0, 0.0, 0.0, 0.0, 1.0])
            c_rand = rng.uniform(0.5, 1.5, size=m)
            r2 = linprog(c_rand, A_eq=A_eq2, b_eq=b_eq2, bounds=[(0.0, None)] * m, method="highs")
            if r2.success:
                cert = exact_nullspace_positive(rows_int, r2.x)
                if cert is not None:
                    break
    assert cert is not None, "Failed to extract exact Farkas certificate!"
    verify_farkas(rows_int, cert)
    return False, cert


def main():
    t0 = time.time()
    # Build BSP tree with exact Farkas certificates for every pruned branch!
    # Tree node format:
    #   Internal split: {"t": "S", "h": h_idx, "p": pos_child, "n": neg_child}
    #   Pruned-neg (pos implied): {"t": "P", "h": h_idx, "f": farkas_for_neg, "c": pos_child}
    #   Pruned-pos (neg implied): {"t": "N", "h": h_idx, "f": farkas_for_pos, "c": neg_child}
    #   Wait: if we don't add implied rows, we don't even need to emit P/N nodes in the BSP tree!
    #   Wait: we ONLY need to certify the 14 adjacent ordering inequalities at each leaf!
    #   If a leaf is reached by splitting on a subset of hyperplanes, then EVERY generic point in P0
    #   satisfies either h > 0 or -h > 0 at every split node, so it lands in SOME leaf!
    #   AND at each leaf, we certify all 14 ordering inequalities directly from the leaf's active rows!
    #   WAIT A SECOND!! THAT MEANS WE DON'T EVEN NEED PRUNED-BRANCH FARKAS CERTIFICATES AT ALL
    #   IF EVERY INTERNAL NODE HAS BOTH CHILDREN — wait: if we skip h when one side is empty,
    #   we STILL need to know that the skipped side is empty ONLY if we dropped it; if we simply
    #   DO NOT SPLIT on h when one side is empty, then the current node ALREADY covers BOTH sides
    #   (the empty side has 0 points, and the leaf's active rows certify all 14 ordering inequalities
    #   including h!)!!
    #   OH!! GENIUS!!
    #   Think about that:
    #   Any binary tree where each internal node splits on `h > 0` vs `-h > 0` (BOTH children present!)
    #   AUTOMATICALLY partitions 100% of generic points of P0 into its leaves with ZERO Farkas certificates
    #   needed for the tree itself!!
    #   All we need at each leaf is:
    #   1) Certify all 14 ordering inequalities `s_{ord[k+1]} - s_{ord[k]} > 0` from the leaf's rows!
    #   2) Certify all excluded rank triples from the leaf's rows!
    #   WAIT: what if we DO skip splitting when one side is empty? Then every generic point in P0
    #   STILL reaches a leaf (because we didn't discard anything — we just didn't split!), and at
    #   the leaf, certifying the 14 ordering inequalities proves that the leaf's active rows ALREADY
    #   imply the full ordering of all 15 sums!!

    leaf_count = 0
    farkas_count = 0

    def build_tree(h_idx, rows):
        nonlocal leaf_count, farkas_count
        if h_idx == len(HYPS):
            ok, pt = test_strict_feasible(rows)
            assert ok, "Leaf unexpectedly infeasible!"
            leaf_count += 1
            # Compute sorted order of 15 C-interval sums at pt
            c_sums = [sum(C_MAT[i][k] * pt[k] for k in range(5)) for i in range(15)]
            order_c = sorted(range(15), key=lambda i: c_sums[i])
            # Certify all 14 adjacent strict inequalities: d = C_MAT[order_c[k+1]] - C_MAT[order_c[k]] > 0
            # Certify via Farkas on rows + [-d], ensuring coeff on -d (last row) is > 0!
            ord_certs = []
            for k in range(14):
                u, v = order_c[k + 1], order_c[k]
                neg_d = tuple(C_MAT[v][j] - C_MAT[u][j] for j in range(5))
                ok_d, cert_d = test_strict_feasible(rows + [neg_d])
                assert not ok_d, f"Ordering inequality failed at leaf {leaf_count}!"
                # Ensure last row (-d) has positive coeff! (Since rows itself is feasible, last row MUST have coeff > 0!)
                assert any(idx == len(rows) and coeff > 0 for idx, coeff in cert_d)
                ord_certs.append(cert_d)
                farkas_count += 1

            # Now certify infeasible unordered triples (r0 <= r1 <= r2) using monotonicity!
            # S_rows[0] = 0, S_rows[1..15] = C_MAT[order_c[r-1]], S_rows[16] = (1,1,1,1,1)
            S_rows = [(0, 0, 0, 0, 0)] + [tuple(C_MAT[ci]) for ci in order_c] + [(1, 1, 1, 1, 1)]
            ONES = (1, 1, 1, 1, 1)

            # Classify each unordered triple (r0 <= r1 <= r2):
            # - L_infeas: L > 0 infeasible on rows (upward-closed!)
            # - U_infeas: U > 0 infeasible on rows (downward-closed!)
            # - J_infeas: L > 0 and U > 0 jointly infeasible on rows
            # - feas: feasible!
            L_infeas = set()
            U_infeas = set()
            J_infeas = {}
            s_pt = [0.0] + [c_sums[ci] for ci in order_c] + [1.0]

            # Compute minimal L_infeas (iterate r0, r1, r2 ascending; skip if dominated by existing L_infeas)
            L_certs = {}
            for r0 in range(16):
                for r1 in range(r0, 16):
                    for r2 in range(r1, 16):
                        if any((a <= r0 and b <= r1 and c <= r2) for (a, b, c) in L_certs):
                            L_infeas.add((r0, r1, r2))
                            continue
                        if s_pt[r0] + s_pt[r1] + s_pt[r2] < 1.0 - 1e-11:
                            continue
                        L = tuple(ONES[j] - S_rows[r0][j] - S_rows[r1][j] - S_rows[r2][j] for j in range(5))
                        ok_l, cert_l = test_strict_feasible(rows + [L])
                        if not ok_l:
                            L_certs[(r0, r1, r2)] = cert_l
                            L_infeas.add((r0, r1, r2))
                            farkas_count += 1

            # Compute maximal U_infeas (iterate r0, r1, r2 descending; skip if dominated by existing U_infeas)
            U_certs = {}
            for r0 in range(15, -1, -1):
                for r1 in range(15, r0 - 1, -1):
                    for r2 in range(15, r1 - 1, -1):
                        if any((a >= r0 and b >= r1 and c >= r2) for (a, b, c) in U_certs):
                            U_infeas.add((r0, r1, r2))
                            continue
                        if s_pt[r0 + 1] + s_pt[r1 + 1] + s_pt[r2 + 1] > 1.0 + 1e-11:
                            continue
                        U = tuple(S_rows[r0 + 1][j] + S_rows[r1 + 1][j] + S_rows[r2 + 1][j] - ONES[j] for j in range(5))
                        ok_u, cert_u = test_strict_feasible(rows + [U])
                        if not ok_u:
                            U_certs[(r0, r1, r2)] = cert_u
                            U_infeas.add((r0, r1, r2))
                            farkas_count += 1

            # Check remaining triples for joint infeasibility
            for r0 in range(16):
                for r1 in range(r0, 16):
                    for r2 in range(r1, 16):
                        tr = (r0, r1, r2)
                        if tr in L_infeas or tr in U_infeas:
                            continue
                        if s_pt[r0] + s_pt[r1] + s_pt[r2] < 1.0 - 1e-11 and s_pt[r0 + 1] + s_pt[r1 + 1] + s_pt[r2 + 1] > 1.0 + 1e-11:
                            continue
                        L = tuple(ONES[j] - S_rows[r0][j] - S_rows[r1][j] - S_rows[r2][j] for j in range(5))
                        U = tuple(S_rows[r0 + 1][j] + S_rows[r1 + 1][j] + S_rows[r2 + 1][j] - ONES[j] for j in range(5))
                        ok_j, cert_j = test_strict_feasible(rows + [L, U])
                        if not ok_j:
                            J_infeas[tr] = cert_j
                            farkas_count += 1

            if leaf_count % 50 == 0:
                print(f"  Built {leaf_count} leaves in {time.time()-t0:.1f}s (total Farkas certs: {farkas_count})")
            return {
                "t": "L",
                "ord": order_c,
                "oc": ord_certs,
                "lc": [[list(k), v] for k, v in sorted(L_certs.items())],
                "uc": [[list(k), v] for k, v in sorted(U_certs.items())],
                "jc": [[list(k), v] for k, v in sorted(J_infeas.items())],
            }

        h = HYPS[h_idx]
        neg_h = tuple(-x for x in h)
        ok_p, _ = test_strict_feasible(rows + [h], need_cert=False)
        ok_n, _ = test_strict_feasible(rows + [neg_h], need_cert=False)
        if ok_p and ok_n:
            return {
                "t": "S",
                "h": h_idx,
                "p": build_tree(h_idx + 1, rows + [h]),
                "n": build_tree(h_idx + 1, rows + [neg_h]),
            }
        elif ok_p or ok_n:
            # Do not split: current node's rows already imply the ordering!
            return build_tree(h_idx + 1, rows)
        else:
            raise RuntimeError("Both sides infeasible at internal node!")

    tree = build_tree(0, list(BASE_ROWS))
    dt = time.time() - t0
    print(f"Done! {leaf_count} leaves, {farkas_count} exact integer Farkas certs in {dt:.1f}s")
    out = {
        "hyps": [list(h) for h in HYPS],
        "base_rows": [list(r) for r in BASE_ROWS],
        "tree": tree,
    }
    with open("cert_542.json", "w") as f:
        json.dump(out, f, separators=(",", ":"))
    import os
    print(f"Saved cert_542.json ({os.path.getsize('cert_542.json') / 1024:.1f} KB)")


if __name__ == "__main__":
    main()
