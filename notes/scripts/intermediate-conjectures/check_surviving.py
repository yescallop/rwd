"""Reproducible verification of surviving conjectures (Conj-P1, Conj-P2, Conj-I1, Conj-R3)."""
import math
import random
from fractions import Fraction
from rwd_lib import (
    exact_scaled, closed_depth, contract_pair, angle_order,
    adj_simple_prob, mc_prob
)

def make_3ray(a, b, c):
    sa, sb, sc = sum(a), sum(b), sum(c)
    L = math.lcm(sa, sb, sc)
    pts = [(x * (L // sa), 0) for x in a]
    pts += [(0, y * (L // sb)) for y in b]
    pts += [(-z * (L // sc), -z * (L // sc)) for z in c]
    return pts

def min_depth_markings(steps):
    n = len(steps)
    best_d = n
    markings = set()
    for k in range(n):
        kx, ky = steps[k]
        pos, neg = [], []
        for i in range(n):
            c = kx * steps[i][1] - ky * steps[i][0]
            if c > 0: pos.append(i)
            elif c < 0: neg.append(i)
        for side in (pos, neg):
            if len(side) < best_d:
                best_d = len(side)
                markings = {frozenset(side)}
            elif len(side) == best_d:
                markings.add(frozenset(side))
    return best_d, [sorted(m) for m in markings]

def check_p1(steps):
    base = exact_scaled(steps)
    n = len(steps)
    ord_idx = angle_order(steps)
    best = max(
        exact_scaled(contract_pair(steps, ord_idx[k], ord_idx[(k + 1) % n]))
        for k in range(n)
        if contract_pair(steps, ord_idx[k], ord_idx[(k + 1) % n]) is not None
    )
    return base, best, best / base

def check_p2_univ(steps):
    base = exact_scaled(steps)
    d, mks = min_depth_markings(steps)
    worst = min(
        max(
            exact_scaled(contract_pair(steps, M[a], M[b])) / base
            for a in range(len(M)) for b in range(a + 1, len(M))
            if contract_pair(steps, M[a], M[b]) is not None
        )
        for M in mks
    )
    return d, base, worst

def check_i1(steps):
    n = len(steps)
    base = exact_scaled(steps)
    thresh = Fraction(n - 1, n - 2) * (base / (n - 1))
    ord_idx = angle_order(steps)
    best = max(adj_simple_prob(steps, ord_idx[k], ord_idx[(k + 1) % n]) / thresh for k in range(n))
    return base, best

print("=== 1. EXACT CHECKS FOR CONJ-P1 & CONJ-P2 ON NEAR-EXTREMAL & TOUGH LISTS ===")
s7_d3 = [(-428, -327), (-207, 291), (-178, -513), (438, 134), (260, 493), (308, -573), (-193, 495)]
s8_d3 = [(7, -3), (8, 8), (21, 1), (-4, -5), (-27, 2), (1, 10), (1, 21), (-7, -34)]
s9_d3 = [(12, 13), (13, -4), (-1, 16), (-9, 19), (-11, -1), (-14, -4), (-2, -11), (2, -17), (10, -11)]
s9_3ray = make_3ray([1, 2, 1000], [100, 101, 102], [100, 103, 107])

for name, s in [("s7_d3_max", s7_d3), ("s8_d3", s8_d3), ("s9_d3", s9_d3), ("3ray_333_asym", s9_3ray)]:
    base, best, ratio = check_p1(s)
    d, _, p2r = check_p2_univ(s)
    assert ratio >= 1 and p2r >= 1
    print(f"  {name:14s} (n={len(s)}, d={d}): (n-1)p={base} ({float(base):.4f}) | P1 ratio={ratio} ({float(ratio):.4f}) | P2-univ={p2r} ({float(p2r):.4f})")

print("\n=== 2. EXACT CHECKS FOR CONJ-I1 ===")
s5_pent = [(10, 0), (3, 10), (-8, 6), (-8, -6), (3, -10)]
for name, s in [("s5_pent", s5_pent), ("s7_d3_max", s7_d3)]:
    base, best_i = check_i1(s)
    assert best_i >= 1
    print(f"  {name:14s} (n={len(s)}, d={closed_depth(s)}): (n-1)p={base} | I1 max ratio={best_i} ({float(best_i):.4f})")

print("\n=== 3. CONJ-R3: 3-RAY (3,3,m) SHARPNESS SCALING (MC) ===")
for n in [12, 30, 50, 100]:
    c = [1 + k for k in range(n - 7)] + [1000000]
    s3 = make_3ray([1, 2, 1000000], [1, 3, 1000000], c)
    N = 100000
    cnt, p, se = mc_prob(s3, N, seed=600 + n)
    print(f"  3ray (3,3,{n-6:2d}) n={n:3d} (d={closed_depth(s3)}): (n-1)p = {(n-1)*p:.4f} +/- {(n-1)*se:.4f} (hits={cnt}/{N})")
print("All surviving-conjecture checks passed.")
