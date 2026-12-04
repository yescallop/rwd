"""Exact counterexamples to pooling within one minimum depth-three marking."""

import argparse
import json
import math
from fractions import Fraction
from pathlib import Path

from verify_marked_ray import (
    angle_order_distinct,
    candidate_critical_params,
    closed_depth,
    conical_absorb,
    count_blocked_slots_pure_python,
    diff_masks,
    eval_int_at_lam,
    exact_count,
    exact_mask_bytes,
    find_depth3_markings,
    is_general_position,
    simplest_rational_between,
)


def verify_pooled_fixture(name, steps):
    ord_idx = angle_order_distinct(steps)
    gp = is_general_position(steps)
    mks = find_depth3_markings(steps, ord_idx)
    n = len(steps)
    c0 = exact_count(steps)
    T0 = Fraction(c0, math.factorial(n - 2))
    moves = {}
    for pos in range(n):
        k = ord_idx[pos]
        i, j = ord_idx[(pos - 1) % n], ord_idx[(pos + 1) % n]
        s2 = conical_absorb(steps, k, i, j)
        assert s2 is not None
        c2 = exact_count(s2)
        T2 = Fraction(c2, math.factorial(n - 3))
        moves[k] = {
            "k": k, "i": i, "j": j,
            "C_after": c2, "T_after": str(T2),
            "ratio": str(Fraction((n - 2) * c2, c0)),
            "ratio_float": float(Fraction((n - 2) * c2, c0)),
            "depth_after": closed_depth(s2),
            "target_gp": is_general_position(s2),
        }

    assert all(moves[k]["depth_after"] == 2 for M in mks for k in M)
    marking_evals = []
    for M in mks:
        sc2 = sum(moves[k]["C_after"] for k in M)
        margin = (n - 2) * sc2 - 3 * c0
        R = Fraction((n - 2) * sc2, 3 * c0)
        best_in_M = max(Fraction(moves[k]["ratio"]) for k in M)
        marking_evals.append({
            "marking_ccw": M,
            "sum_C_after": sc2,
            "pooled_margin": margin,
            "pooled_ratio": str(R),
            "pooled_ratio_float": float(R),
            "best_ratio_in_M": str(best_in_M),
            "best_ratio_in_M_float": float(best_in_M),
            "all_targets_gp": all(moves[k]["target_gp"] for k in M),
        })

    union_M = sorted({x for M in mks for x in M})
    best_union = max(Fraction(moves[k]["ratio"]) for k in union_M)
    union_avg = Fraction((n - 2) * sum(moves[k]["C_after"] for k in union_M), len(union_M) * c0)
    marking_avg = Fraction(sum(Fraction(me["pooled_ratio"]) for me in marking_evals), len(marking_evals))
    worst_me = min(marking_evals, key=lambda x: x["pooled_margin"])

    print(f"\n=== {name} (n={n}, exact d=3, GP={gp}, C(s)={c0}, T(s)={T0} = {float(T0):.6f}) ===")
    for me in marking_evals:
        tag = " <-- POOLED FAILS!" if me["pooled_margin"] < 0 else ""
        print(f"  M={me['marking_ccw']}: sum C'={me['sum_C_after']}, margin={me['pooled_margin']:+d}, "
              f"R_pool={me['pooled_ratio']} ({me['pooled_ratio_float']:.6f}), best_in_M={me['best_ratio_in_M']} ({me['best_ratio_in_M_float']:.5f}), targets_GP={me['all_targets_gp']}{tag}")
    print(f"  Union {union_M}: best={best_union} ({float(best_union):.5f}), union_avg={union_avg} ({float(union_avg):.5f}), marking_avg={marking_avg} ({float(marking_avg):.5f})")

    return {
        "name": name, "n": n, "closed_depth": 3, "is_general_position": gp,
        "steps": [list(v) for v in steps], "angle_order_ccw": ord_idx,
        "C_before": c0, "T_before": str(T0),
        "markings": marking_evals,
        "worst_marking": worst_me,
        "union_of_markings": union_M,
        "best_union_ratio": str(best_union),
        "union_average_ratio": str(union_avg),
        "marking_average_ratio": str(marking_avg),
        "all_eligible_moves": [moves[k] for k in ord_idx],
    }


def analyze_failing_marking_deformation(name, steps, M):
    ord_idx = angle_order_distinct(steps)
    n = len(steps)
    pos_of = {idx: p for p, idx in enumerate(ord_idx)}
    c0, mask0 = exact_mask_bytes(steps)
    assert c0 == exact_count(steps)
    print(f"\n=== Exact Set-Level Deformation & Endpoint Decomposition for {name}, failing M={M} ===")
    records = []
    sum_L = sum_B = 0
    for role, k in zip(["outer_CW", "middle", "outer_CCW"], M):
        p = pos_of[k]
        i, j = ord_idx[(p - 1) % n], ord_idx[(p + 1) % n]
        sorted_lams, _, u, v, alpha, beta = candidate_critical_params(steps, k, i, j)
        bounds = [Fraction(0)] + sorted_lams + [Fraction(1)]
        mid_masks = [
            exact_mask_bytes(eval_int_at_lam(u, v, simplest_rational_between(bounds[r], bounds[r + 1])))[1]
            for r in range(len(bounds) - 1)
        ]
        assert mid_masks[0] == mask0
        total_G = total_L = total_P = set_events = net_events = 0
        for idx, lam in enumerate(sorted_lams):
            _, b_at = exact_mask_bytes(eval_int_at_lam(u, v, lam))
            cl, _, cr, G, L, P = diff_masks(mid_masks[idx], b_at, mid_masks[idx + 1])
            total_G += G
            total_L += L
            total_P += P
            if G > 0 or L > 0 or P > 0:
                set_events += 1
            if cl != cr:
                net_events += 1
        c_end = sum(mid_masks[-1])
        assert c0 + total_G - total_L == c_end
        s_prime = conical_absorb(steps, k, i, j)
        c_prime = exact_count(s_prime)
        c_py, sum_b, min_b, max_b = count_blocked_slots_pure_python(s_prime, (-steps[k][0], -steps[k][1]))
        assert c_py == c_prime and (n - 1) * c_prime - sum_b == c_end
        L_k = c0 - c_end
        B_k = sum_b - c_prime
        sum_L += L_k
        sum_B += B_k
        print(f"  {role:9s} k={k}->({i},{j}) [len={math.hypot(*steps[k]):.1f}, a={float(alpha):.3f}, b={float(beta):.3f}]: "
              f"roots={len(sorted_lams):3d}, set_ev={set_events:2d} (net={net_events:2d}), G=+{total_G}, L=-{total_L}, P={total_P} | "
              f"L_k={L_k:+5d}, B_k={B_k:4d} (avg_b={sum_b/c_prime:.3f}), B_k-L_k={B_k-L_k:+5d}")
        records.append({
            "role": role, "k": k, "i": i, "j": j,
            "alpha": str(alpha), "beta": str(beta),
            "candidate_roots": len(sorted_lams),
            "set_events": set_events, "net_events": net_events,
            "total_set_G": total_G, "total_set_L": total_L, "total_P": total_P,
            "C_0": c0, "C_1_minus": c_end, "C_prime": c_prime,
            "L_k": L_k, "B_k": B_k, "B_k_minus_L_k": B_k - L_k,
            "min_b": min_b, "max_b": max_b, "avg_b": sum_b / c_prime,
        })
    print(f"  POOLED TOTALS on M={M}: sum L_k = {sum_L}, sum B_k = {sum_B}, sum(B_k - L_k) = {sum_B - sum_L} (matches margin!)")
    assert sum_B - sum_L == (n - 2) * sum(r["C_prime"] for r in records) - 3 * c0
    return {"name": name, "marking": M, "sum_L": sum_L, "sum_B": sum_B, "pooled_margin": sum_B - sum_L, "rays": records}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", type=Path, help="write generated fixture and deformation records")
    args = parser.parse_args()
    p9 = [(-1, 0), (25, -2), (333, -386), (4, -2), (457, -1495), (5, -3), (-650, 1669), (-45, 34), (-128, 185)]
    p10 = [(-2, 0), (20, -3), (669, -770), (8, -4), (914, -2990), (10, -6), (-1300, 3338), (-90, 68), (-256, 370), (27, -3)]

    r9 = verify_pooled_fixture("P9_gp_n9_d3", p9)
    r10 = verify_pooled_fixture("P10_gp_n10_d3", p10)
    assert r9["worst_marking"]["pooled_margin"] == -1224
    assert r10["worst_marking"]["pooled_margin"] == -2592
    assert r9["is_general_position"] and r9["worst_marking"]["all_targets_gp"]
    assert r10["is_general_position"] and r10["worst_marking"]["all_targets_gp"]

    assert all(len(r["markings"]) == 3 and r["worst_marking"]["marking_ccw"] == [6, 8, 7]
               for r in (r9, r10))
    assert all(Fraction(r["union_average_ratio"]) > 1 and Fraction(r["marking_average_ratio"]) > 1
               and all(Fraction(m["best_ratio_in_M"]) > 1 for m in r["markings"]) for r in (r9, r10))
    decomp9 = analyze_failing_marking_deformation("P9_gp_n9_d3", p9, [6, 8, 7])

    out = {"counterexamples": [r9, r10], "P9_exact_deformation_decomposition": decomp9}
    assert (decomp9["sum_L"], decomp9["sum_B"], decomp9["pooled_margin"]) == (4472, 3248, -1224)
    if args.json is not None:
        args.json.write_text(json.dumps(out, indent=2) + "\n")
    print("\nAll exact assertions passed.")


if __name__ == "__main__":
    main()
