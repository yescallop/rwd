"""Exact finite verification of surviving candidates (EAR-ADJ-GP, EAR-M-EXIST,
CA-ADJ, CA-RAY, EAR-UPPER) and falsified stronger variants (G11-G14)."""
from fractions import Fraction
from itertools import combinations
import math
from rwd_ext_lib import (
    angle_order, conical_absorb, contract_pair,
    exact_chord_stats, exact_count, exact_scaled, min_depth_markings,
)


def det(a, b):
    return a[0] * b[1] - a[1] * b[0]


def is_general_position(steps):
    """Check the subset-sum conditions of Rwd.StepList.IsGeneralPosition."""
    labels = range(len(steps))
    sums = {}
    for size in labels[1:]:
        for subset in combinations(labels, size):
            x = sum(steps[i][0] for i in subset)
            y = sum(steps[i][1] for i in subset)
            if not x or not y:
                return False
            sums[frozenset(subset)] = (x, y)
    return all(
        det(va, vb) != 0
        for (a, va), (b, vb) in combinations(sums.items(), 2)
        if len(a) + len(b) < len(steps) and a.isdisjoint(b)
    )


def check_signed_counts(steps, stats):
    for i, j in combinations(range(len(steps)), 2):
        if det(steps[i], steps[j]) == 0:
            continue
        contracted = exact_count(contract_pair(steps, i, j))
        assert stats["ear"][i][j] <= contracted
        assert stats["neg"][i][j] <= contracted


def eval_ear_candidates(steps):
    st = exact_chord_stats(steps)
    check_signed_counts(steps, st)
    n = len(steps)
    tot = st["N0"]
    ord_idx = angle_order(steps)
    adj_pairs = [
        (min(ord_idx[k], ord_idx[(k + 1) % n]), max(ord_idx[k], ord_idx[(k + 1) % n]))
        for k in range(n)
    ]
    all_pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    max_all = max(Fraction((n - 2) * st["ear"][i][j], tot) for i, j in all_pairs)
    max_adj = max(Fraction((n - 2) * st["ear"][i][j], tot) for i, j in adj_pairs)
    denom = math.factorial(n - 3)
    ear_upper = max(Fraction(st[k][i][j], denom) for i, j in all_pairs for k in ("ear", "neg"))
    avg_ears = Fraction(st["total_ears"], tot)
    d, mks = min_depth_markings(steps)
    ear_m_exist = None
    ear_m_univ = None
    avg_ear_m = None
    if d >= 2:
        ear_m_exist = max(
            max(Fraction((n - 2) * st["ear"][min(M[a], M[b])][max(M[a], M[b])], tot)
                for a in range(d) for b in range(a + 1, d))
            for M in mks
        )
        ear_m_univ = min(
            max(Fraction((n - 2) * st["ear"][min(M[a], M[b])][max(M[a], M[b])], tot)
                for a in range(d) for b in range(a + 1, d))
            for M in mks
        )
        pairs_cnt = d * (d - 1) // 2
        avg_ear_m = min(
            Fraction((n - 2) * sum(
                st["ear"][min(M[a], M[b])][max(M[a], M[b])]
                for a in range(d) for b in range(a + 1, d)
            ), pairs_cnt * tot)
            for M in mks
        )
    return {
        "n": n, "d": d, "N0": tot, "T": exact_scaled(steps),
        "max_all": max_all, "max_adj": max_adj, "ear_upper": ear_upper,
        "avg_ears": avg_ears, "ear_m_exist": ear_m_exist,
        "ear_m_univ": ear_m_univ, "avg_ear_m": avg_ear_m,
    }


def eval_ca_adj(steps):
    n = len(steps)
    base = exact_scaled(steps)
    ord_idx = angle_order(steps)
    ratios = []
    for pos in range(n):
        k = ord_idx[pos]
        i = ord_idx[(pos - 1) % n]
        j = ord_idx[(pos + 1) % n]
        ca = conical_absorb(steps, k, i, j)
        if ca is not None:
            ratios.append((k, exact_scaled(ca) / base))
    return base, max(r for _, r in ratios), min(r for _, r in ratios), ratios


print("=== 1. SURVIVING CANDIDATES ON EXISTING & NEAR-EXTREMAL WITNESSES ===")
witnesses = [
    ("G1_n5", [(-26, 16), (4, 120), (-274, 93), (79, 27), (217, -256)]),
    ("G2_n5", [(-258, -86), (-425, 86), (265, -111), (161, 111), (257, 0)]),
    ("G3_n6", [(165, 199), (-238, -54), (13, -3), (-178, 150), (240, -112), (-2, -180)]),
    ("G4_n5", [(-39, -27), (1, 34), (0, -16), (39, -28), (-1, 37)]),
    ("G5_n7", [(-104, 47), (112, -123), (-98, -32), (-130, 223), (-140, 87), (82, -183), (278, -19)]),
    ("s5_pent", [(10, 0), (3, 10), (-8, 6), (-8, -6), (3, -10)]),
    ("s7_d3", [(-428, -327), (-207, 291), (-178, -513), (438, 134), (260, 493), (308, -573), (-193, 495)]),
    ("s8_d3", [(7, -3), (8, 8), (21, 1), (-4, -5), (-27, 2), (1, 10), (1, 21), (-7, -34)]),
    ("s9_d3", [(12, 13), (13, -4), (-1, 16), (-9, 19), (-11, -1), (-14, -4), (-2, -11), (2, -17), (10, -11)]),
]
for name, s in witnesses:
    er = eval_ear_candidates(s)
    assert er["max_adj"] >= 1
    assert er["ear_upper"] <= 2
    if er["d"] >= 2:
        assert er["ear_m_exist"] >= 1
    ca_msg = ""
    if len(s) <= 8:
        _, ca_max, _, _ = eval_ca_adj(s)
        assert ca_max >= 1
        ca_msg = f" | CA-ADJ={ca_max}"
    print(
        f"  {name:8s} (n={er['n']}, d={er['d']}, T={er['T']}): "
        f"EAR-ADJ={er['max_adj']} | EAR-M-EXIST={er['ear_m_exist']} | "
        f"EAR-UPPER={er['ear_upper']}{ca_msg}"
    )

print("\n=== 2. PERTURBATION RECOVERY OF 007'S TIED-RAY STRICT-EAR OBSTRUCTION ===")
eq333 = [(1, 0)] * 3 + [(0, 1)] * 3 + [(-1, -1)] * 3
er_tied = eval_ear_candidates(eq333)
assert er_tied["max_all"] == Fraction(35, 36) < 1  # (n-2)*5/36 = 35/36
pert_eq333 = [
    (10000, 1), (10000, -3), (10000, 2),
    (2, 10000), (-5, 10000), (3, 10000),
    (-10001, -10002), (-9998, -9997), (-10001, -10001),
]
er_pert = eval_ear_candidates(pert_eq333)
assert er_pert["max_adj"] == Fraction(1806, 1345) > 1  # 7 * 258/1345
print(f"  Tied eq333:      T={er_tied['T']}, (n-2)*max_ear={er_tied['max_all']} ({float(er_tied['max_all']):.4f})")
print(f"  Perturbed eq333: T={er_pert['T']}, (n-2)*max_ear_adj={er_pert['max_adj']} ({float(er_pert['max_adj']):.4f})")

# The archive's first perturbation still has collinear disjoint subset sums.
assert not is_general_position(pert_eq333)
gp_eq333 = [
    (9999999, 1005), (9999999, -3003), (9999995, 2003),
    (1999, 9999998), (-5001, 9999997), (2995, 10000005),
    (-10001003, -10002002), (-9998005, -9997004), (-10000978, -10000999),
]
assert is_general_position(gp_eq333)
er_gp = eval_ear_candidates(gp_eq333)
assert er_gp["N0"] == 5394 and er_gp["max_adj"] == Fraction(112, 87) > 1
print(f"  General position: hits={er_gp['N0']}, (n-2)*max_ear_adj={er_gp['max_adj']}")

print("\n=== 3. 4-RAY ABSORPTION (2,2,2)+1 WITNESS ===")
p_sharp = [16, 459, 34, 96, 483, 255, 29]
a1, a2, b1, b2, ex, ey, t1 = p_sharp
tx, ty = a1 + a2 + ex, b1 + b2 + ey
s_4ray = [
    (a1 * 100, 0), (a2 * 100, 0), (0, b1 * 100), (0, b2 * 100),
    (-tx * t1, -ty * t1), (-tx * (100 - t1), -ty * (100 - t1)), (ex * 100, ey * 100),
]
b4 = exact_scaled(s_4ray)
ca4_vals = [exact_scaled(conical_absorb(s_4ray, 6, i, j)) / b4 for i in (0, 1) for j in (2, 3)]
assert max(ca4_vals) == Fraction(25, 24) >= 1
print(f"  4-ray (2,2,2)+1 sharpest: base T={b4}, max CA-RAY ratio={max(ca4_vals)} ({float(max(ca4_vals)):.5f})")

print("\n=== 4. FALSIFIED STRONGER VARIANTS (G11-G14) ===")
# G11: a failure on degenerate lists for the universal-over-markings variants
g11 = [(1, 120), (-108, 351), (5, -41), (-327, -39), (-350, -125), (122, -381), (657, 115)]
er11 = eval_ear_candidates(g11)
assert not is_general_position(g11)
assert det(g11[4], tuple(a + b for a, b in zip(g11[0], g11[6]))) == 0
assert [0, 5, 6] in min_depth_markings(g11)[1]
pairs11 = list(combinations((0, 5, 6), 2))
stats11 = exact_chord_stats(g11)
assert [stats11["ear"][i][j] for i, j in pairs11] == [32, 32, 32]
assert [stats11["neg"][i][j] for i, j in pairs11] == [0, 22, 16]
assert er11["d"] == 3 and er11["ear_m_univ"] == Fraction(40, 41) < 1
assert er11["ear_m_exist"] == Fraction(105, 82) > 1
# Verify P2 still holds on the failing marking M=[0,5,6]
p2_g11 = max(exact_scaled(contract_pair(g11, a, b)) / er11["T"] for a, b in [(0, 5), (0, 6), (5, 6)])
assert p2_g11 == Fraction(105, 82) > 1
print(f"  G11 (degenerate, n=7, d=3): worst_M_ear={er11['ear_m_univ']} < 1 | EAR-M-EXIST={er11['ear_m_exist']} | P2={p2_g11}")

# G12: a failure of averaging over a fixed marking on degenerate lists
g12 = [(-85, 16), (-405, 333), (164, 346), (219, 97), (-349, -419), (206, -177), (250, -196)]
er12 = eval_ear_candidates(g12)
assert not is_general_position(g12)
assert det(g12[0], tuple(a + b for a, b in zip(g12[3], g12[5]))) == 0
assert er12["d"] == 3 and er12["avg_ear_m"] == Fraction(85, 89) < 1
assert er12["ear_m_univ"] == Fraction(100, 89) > 1
print(f"  G12 (degenerate, n=7, d=3): worst_avg_ear={er12['avg_ear_m']} < 1 | worst_max_ear={er12['ear_m_univ']}")

# G13: Global unweighted ear-pigeonhole E[E(P)|sim] >= C(n,2)/(n-2) fails on G3_n6
g13 = [(165, 199), (-238, -54), (13, -3), (-178, 150), (240, -112), (-2, -180)]
er13 = eval_ear_candidates(g13)
pigeon = Fraction(6 * 5, 2 * 4)
assert er13["avg_ears"] == Fraction(41, 11) < pigeon
print(f"  G13 (global ear pigeonhole, n=6, d=2): avg_ears={er13['avg_ears']} < {pigeon}")

# A general-position witness for the global unweighted ear-count failure.
gp_g13 = [(679, 985), (-1074, -223), (74, -23), (-813, 702), (1260, -500), (-126, -941)]
assert is_general_position(gp_g13)
er13_gp = eval_ear_candidates(gp_g13)
assert er13_gp["N0"] == 44 and er13_gp["avg_ears"] == Fraction(41, 11) < pigeon
print(f"  G13 in general position: avg_ears={er13_gp['avg_ears']} < {pigeon}")

# G14: Universal-over-k CA-ADJ fails at n=6, d=2
g14 = [(-158, 1), (-182, -109), (-28, 60), (157, -99), (-131, -209), (342, 356)]
assert is_general_position(g14)
b14, max14, min14, ratios14 = eval_ca_adj(g14)
assert b14 == Fraction(11, 6)
assert dict(ratios14)[1] == Fraction(8, 11)
# All six ray classes are singletons, so a prescribed eligible ray has one absorption.
assert exact_count(conical_absorb(g14, 1, 0, 4)) == 8
assert min14 == Fraction(8, 11) < 1 and max14 >= 1
print(f"  G14 (prescribed ray, n=6, d=2): min_k ratio={min14} < 1 | max_k ratio={max14}")

print("\nAll exact finite checks passed.")
