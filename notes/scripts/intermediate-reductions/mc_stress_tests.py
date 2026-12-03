"""Fixed-seed Monte Carlo stress tests for EAR-ADJ-GP, EAR-M-EXIST, and CA-ADJ
on perturbed regular n-gons, multiscale, strip-collapse, and perturbed 3-ray lists."""
import math
import random
from rwd_ext_lib import (
    angle_order, conical_absorb, mc_chord_stats,
    mc_prob, min_depth_markings,
)


def make_reg_ngon(n, R=100000, pert=13, seed=1):
    rng = random.Random(seed)
    pts = []
    for k in range(n - 1):
        ang = 2 * math.pi * k / n
        x = int(round(R * math.cos(ang))) + (rng.randint(-pert, pert) if pert else 0)
        y = int(round(R * math.sin(ang))) + (rng.randint(-pert, pert) if pert else 0)
        pts.append((x, y))
    pts.append((-sum(p[0] for p in pts), -sum(p[1] for p in pts)))
    return pts


def make_multiscale(n, d=4, seed=2):
    rng = random.Random(seed)
    pts = []
    for k in range(n - d):
        sc = 10 + (k * 7) % 100
        ang = math.pi * (0.15 + 0.7 * (k + 0.5) / (n - d))
        pts.append((int(round(sc * 100 * math.cos(ang))), int(round(sc * 100 * math.sin(ang)))))
    for k in range(d - 1):
        pts.append((rng.randint(-50, 50), -rng.randint(10, 80)))
    pts.append((-sum(p[0] for p in pts), -sum(p[1] for p in pts)))
    return pts


def make_strip(n, seed=2):
    rng = random.Random(seed)
    pts = []
    half = (n - 3) // 2
    for k in range(half):
        pts.append((10000 + k * 17, rng.randint(-15, 15)))
    for k in range(n - 3 - half):
        pts.append((-10000 - k * 19, rng.randint(-15, 15)))
    pts.append((rng.randint(-200, 200), 10000))
    pts.append((rng.randint(-200, 200), -5000))
    pts.append((-sum(p[0] for p in pts), -sum(p[1] for p in pts)))
    return pts


def make_pert_3ray(a, b, c, seed=77):
    rng = random.Random(seed)
    sa, sb, sc = sum(a), sum(b), sum(c)
    L = math.lcm(sa, sb, sc)
    scale = 10000
    pts = [(x * (L // sa) * scale, rng.randint(-50, 50)) for x in a]
    pts += [(rng.randint(-50, 50), y * (L // sb) * scale) for y in b]
    pts += [
        (-z * (L // sc) * scale + rng.randint(-50, 50),
         -z * (L // sc) * scale + rng.randint(-50, 50))
        for z in c[:-1]
    ]
    pts.append((-sum(p[0] for p in pts), -sum(p[1] for p in pts)))
    return pts


print("=== 1. MC STRESS TESTS FOR EAR-ADJ-GP & EAR-M-EXIST ===")
families = [
    ("reg_15", make_reg_ngon(15, seed=115), 400000, 57),
    ("reg_20", make_reg_ngon(20, seed=120), 600000, 62),
    ("multiscale_n25_d4", make_multiscale(25, d=4, seed=2), 250000, 55),
    ("multiscale_n30_d3", make_multiscale(30, d=3, seed=3), 250000, 56),
    ("strip_n20", make_strip(20, seed=2), 250000, 57),
    ("pert_3ray_3_3_14", make_pert_3ray([1, 2, 1000], [1, 3, 1000], list(range(1, 14)) + [1000], seed=77), 200000, 88),
    ("pert_3ray_4_4_16", make_pert_3ray([1, 2, 3, 1000], [1, 3, 5, 1000], list(range(1, 16)) + [1000], seed=78), 200000, 89),
]
for name, s, N, seed in families:
    n = len(s)
    st = mc_chord_stats(s, n_samples=N, seed=seed)
    tot = st["N0"]
    ord_idx = angle_order(s)
    adj_pairs = [
        (min(ord_idx[k], ord_idx[(k + 1) % n]), max(ord_idx[k], ord_idx[(k + 1) % n]))
        for k in range(n)
    ]
    m_adj = max(st["ear"][i][j] for i, j in adj_pairs)
    ear_adj = (n - 2) * m_adj / tot
    d, mks = min_depth_markings(s)
    ear_m_exist = max(
        max((n - 2) * st["ear"][min(M[a], M[b])][max(M[a], M[b])] / tot
            for a in range(d) for b in range(a + 1, d))
        for M in mks
    )
    T_est = (n - 1) * tot / N
    print(
        f"  {name:18s} (n={n:2d}, d={d}, hits={tot:5d}, T~{T_est:.3f}): "
        f"EAR-ADJ~{ear_adj:.4f} | EAR-M-EXIST~{ear_m_exist:.4f} | avg_ears~{st['total_ears']/tot:.2f}"
    )

print("\n=== 2. MC STRESS TESTS FOR CA-ADJ ===")
for name, s in [
    ("multiscale_n25_d4", make_multiscale(25, d=4, seed=2)),
    ("strip_n20", make_strip(20, seed=2)),
]:
    n = len(s)
    _, p0, se0 = mc_prob(s, 100000, seed=11)
    T0, seT0 = (n - 1) * p0, (n - 1) * se0
    ord_idx = angle_order(s)
    best_T, best_se, best_k = -1.0, 0.0, -1
    for pos in range(n):
        k = ord_idx[pos]
        i = ord_idx[(pos - 1) % n]
        j = ord_idx[(pos + 1) % n]
        ca = conical_absorb(s, k, i, j)
        if ca is None:
            continue
        _, pc, sec = mc_prob(ca, 30000, seed=100 + pos)
        Tc = (n - 2) * pc
        if Tc > best_T:
            best_T, best_se, best_k = Tc, (n - 2) * sec, k
    print(
        f"  {name:18s}: base T={T0:.4f}+/-{seT0:.4f} -> "
        f"best CA-ADJ T={best_T:.4f}+/-{best_se:.4f} (ratio={best_T/T0:.4f}, k={best_k})"
    )
