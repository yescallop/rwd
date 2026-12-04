"""Exact union-average counterexamples and checks of marked-ray selection."""

import argparse
import json
import math
from fractions import Fraction
from pathlib import Path

from verify_marked_ray import (
    angle_order_distinct,
    closed_depth,
    conical_absorb,
    det,
    exact_count,
    find_depth3_markings,
    is_general_position,
)


def absorption_ab(steps, k, i, j):
    d = det(steps[i], steps[j])
    na = det(steps[k], steps[j])
    nb = det(steps[i], steps[k])
    if d < 0:
        d, na, nb = -d, -na, -nb
    assert d > 0 and na > 0 and nb > 0
    return Fraction(na, d), Fraction(nb, d)


def verify_fixture(name, steps, expect_union_fail=False, expect_selector_fail=False):
    ord_idx = angle_order_distinct(steps)
    gp = is_general_position(steps)
    mks = find_depth3_markings(steps, ord_idx)
    U = sorted({x for M in mks for x in M})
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
        a, b = absorption_ab(steps, k, i, j)
        moves[k] = {
            "k": k, "i": i, "j": j,
            "in_union": (k in U),
            "alpha": str(a), "beta": str(b), "alpha_plus_beta": float(a + b),
            "C_after": c2,
            "T_after": str(Fraction(c2, math.factorial(n - 3))),
            "ratio": str(Fraction((n - 2) * c2, c0)),
            "ratio_float": float(Fraction((n - 2) * c2, c0)),
            "depth_after": closed_depth(s2),
            "target_gp": is_general_position(s2) if k in U else None,
        }

    sum_U = sum(moves[k]["C_after"] for k in U)
    union_margin = (n - 2) * sum_U - len(U) * c0
    union_avg = Fraction((n - 2) * sum_U, len(U) * c0)
    best_marked = max(Fraction(moves[k]["ratio"]) for k in U)
    best_k = max(U, key=lambda k: Fraction(moves[k]["ratio"]))
    marking_avg = Fraction(
        sum(Fraction((n - 2) * sum(moves[k]["C_after"] for k in M), 3 * c0) for M in mks),
        len(mks),
    )
    all_U_targets_gp = all(moves[k]["target_gp"] for k in U)

    coeff_sum = {k: Fraction(moves[k]["alpha"]) + Fraction(moves[k]["beta"]) for k in U}
    minimizers = [k for k in U if coeff_sum[k] == min(coeff_sum.values())]
    k_ab = minimizers[0]
    r_ab = Fraction(moves[k_ab]["ratio"])
    if expect_selector_fail:
        assert gp and all_U_targets_gp and len(minimizers) == 1
        assert r_ab < 1 < best_marked
    else:
        assert all(Fraction(moves[k]["ratio"]) >= 1 for k in minimizers), name
    assert all(moves[k]["depth_after"] == 2 for k in U)

    if expect_union_fail:
        assert gp and all_U_targets_gp and union_margin < 0 and best_marked > 1

    print(f"=== {name} (n={n}, exact d=3, GP={gp}, U_targets_GP={all_U_targets_gp}) ===")
    print(f"  C(s)={c0}, T(s)={T0} ({float(T0):.6f}), #mks={len(mks)}, U={U} (|U|={len(U)})")
    print(f"  union_margin={union_margin:+d}, union_avg={union_avg} ({float(union_avg):.6f}) | "
          f"best_marked={best_marked} ({float(best_marked):.5f}, k={best_k}) | "
          f"marking_avg={marking_avg} ({float(marking_avg):.5f}) | "
          f"min(a+b) rule: k={k_ab} -> {r_ab} ({float(r_ab):.5f})")
    if expect_union_fail:
        for k in U:
            m = moves[k]
            print(f"    U-ray k={k} -> ({m['i']},{m['j']}): C'={m['C_after']:5d}, ratio={m['ratio']:12s} ({m['ratio_float']:.5f}), "
                  f"a+b={m['alpha_plus_beta']:.3f}, d'={m['depth_after']}, target_GP={m['target_gp']}")

    return {
        "name": name, "n": n, "closed_depth": 3, "is_general_position": gp,
        "all_union_targets_gp": all_U_targets_gp,
        "steps": [list(v) for v in steps], "angle_order_ccw": ord_idx,
        "markings_ccw": mks, "union_U": U,
        "C_before": c0, "T_before": str(T0),
        "union_sum_C_after": sum_U, "union_margin": union_margin,
        "union_avg_ratio": str(union_avg), "union_avg_float": float(union_avg),
        "best_marked_ratio": str(best_marked), "best_marked_float": float(best_marked), "best_marked_k": best_k,
        "marking_avg_ratio": str(marking_avg),
        "min_ab_rule_k": k_ab, "min_ab_rule_ratio": str(r_ab),
        "all_eligible_moves": [moves[k] for k in ord_idx],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", type=Path, help="write generated exact fixture records")
    args = parser.parse_args()
    u9_ce = [(-19, 14), (-20, 21), (360, -397), (5, 10), (81, -837), (7, -14), (-358, 1140), (-19, 20), (-37, 43)]
    u10_ce = [(-22, 13), (-40, 42), (720, -794), (10, 20), (162, -1674), (14, -28), (-716, 2280), (-38, 40), (-74, 86), (-16, 15)]
    u9_uniq_tight = [(689, 1328), (131, 597), (-39, 29), (-1141, -1068), (292, -952), (-33, 19), (-1, -2), (10, -13), (92, 62)]
    u10_uniq_tight = [(52, 106), (-55, 70), (419, 1063), (-14, 29), (-2081, 1210), (1, -51), (443, 407), (-5, -42), (-117, -105), (1357, -2687)]
    best_n9_tight = [(-81, -82), (-111, -2080), (167, -120), (-56, 1632), (-25, 568), (13, -138), (87, -1077), (-8, -54), (14, 1351)]

    # Run the selection rule on all earlier benchmarks.
    m10 = [(-30, 14), (14, -12), (-40, 8), (174, -83), (25, -25), (446, -836), (-185, 180), (-11, 49), (-372, 696), (-21, 9)]
    u9 = [(-22, 0), (17, -17), (-18, 7), (137, -59), (30, -13), (186, -366), (-183, 172), (-31, 46), (-116, 230)]
    u9_2 = [(388, 390), (115, 441), (-303, 829), (-631, -663), (0, -3), (618, -864), (-134, -54), (22, -18), (-75, -58)]
    m9 = [(-51, 23), (14, -12), (-40, 8), (174, -83), (25, -25), (446, -836), (-185, 180), (-11, 49), (-372, 696)]
    p9 = [(-1, 0), (25, -2), (333, -386), (4, -2), (457, -1495), (5, -3), (-650, 1669), (-45, 34), (-128, 185)]
    p10 = [(-2, 0), (20, -3), (669, -770), (8, -4), (914, -2990), (10, -6), (-1300, 3338), (-90, 68), (-256, 370), (27, -3)]

    results = [
        verify_fixture("U9_union_ce", u9_ce, expect_union_fail=True),
        verify_fixture("U10_union_ce", u10_ce, expect_union_fail=True),
        verify_fixture("U9_unique_tightest", u9_uniq_tight, expect_union_fail=False),
        verify_fixture("U10_unique_tightest", u10_uniq_tight, expect_union_fail=False),
        verify_fixture("BestMarked_n9_tightest", best_n9_tight, expect_union_fail=False),
        verify_fixture("M9_ref", m9, expect_union_fail=False),
        verify_fixture("P9_ref", p9, expect_union_fail=False),
        verify_fixture("P10_ref", p10, expect_union_fail=False),
    ]

    expected = [
        (-284, "10465/10536", "595/439", "7175/7024"),
        (-3984, "6986/7069", "9672/7069", "21548/21207"),
    ]
    keys = ("union_margin", "union_avg_ratio", "best_marked_ratio", "marking_avg_ratio")
    assert [tuple(f[k] for k in keys) for f in results[:2]] == expected
    results += [
        verify_fixture("M10_ref", m10),
        verify_fixture("U9_sharpest_ref", u9),
        verify_fixture("U9_unique_ref", u9_2),
    ]
    selector_steps = [
        (-45, 20), (13, -12), (-29, -4), (188, -91), (26, -23),
        (422, -1261), (-195, 202), (-80, 90), (-300, 1079),
    ]
    selector = verify_fixture("S9_selector_ce", selector_steps, expect_selector_fail=True)
    assert (selector["min_ab_rule_k"], selector["min_ab_rule_ratio"]) == (7, "567/569")
    assert selector["best_marked_ratio"] == "882/569"
    results.append(selector)
    if args.json is not None:
        args.json.write_text(json.dumps(results, indent=2) + "\n")
    print("\nAll exact assertions passed.")


if __name__ == "__main__":
    main()
