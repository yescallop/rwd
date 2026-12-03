import math
from fractions import Fraction
from rwd_lib import (
    exact_count, exact_scaled, closed_depth, contract_pair,
    angle_order, mark_stats, adj_simple_prob, crossing_hist, uniquecut_stats
)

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

print("=== VERIFYING THE FINITE WITNESSES FOR G1–G7 EXACTLY ===")

# G1: Average all-pair contraction at n=5 (general position)
g1 = [(-26, 16), (4, 120), (-274, 93), (79, 27), (217, -256)]
b1 = exact_scaled(g1)
vals1 = [exact_scaled(contract_pair(g1, i, j)) for i in range(5) for j in range(i+1, 5) if contract_pair(g1, i, j)]
avg1 = sum(vals1) / len(vals1)
print(f"G1 (avg_all, n=5, d={closed_depth(g1)}): base={b1}, avg_all={avg1}, ratio={avg1/b1} ({float(avg1/b1):.6f})")

# G2: Average angularly-adjacent contraction at n=5, d=2
g2 = [(-258, -86), (-425, 86), (265, -111), (161, 111), (257, 0)]
b2 = exact_scaled(g2)
ord2 = angle_order(g2)
vals2 = [exact_scaled(contract_pair(g2, ord2[k], ord2[(k+1)%5])) for k in range(5)]
avg2 = sum(vals2) / len(vals2)
print(f"G2 (avg_adj, n=5, d={closed_depth(g2)}): base={b2}, avg_adj={avg2}, ratio={avg2/b2} ({float(avg2/b2):.6f})")

# G3: Universal P2 at n=6, d=2
g3 = [(165, 199), (-238, -54), (13, -3), (-178, 150), (240, -112), (-2, -180)]
b3 = exact_scaled(g3)
d3, mks3 = min_depth_markings(g3)
p2_3 = {tuple(M): exact_scaled(contract_pair(g3, M[0], M[1])) for M in mks3}
print(f"G3 (P2-univ, n=6, d={d3}): base={b3}, per-marking={p2_3}, min_ratio={min(p2_3.values())/b3}")

# G4: Step-splitting monotonicity at n=5 -> 6
g4 = [(-39, -27), (1, 34), (0, -16), (39, -28), (-1, 37)]
b4 = exact_scaled(g4)
g4_split = [(p[0]*10, p[1]*10) for k, p in enumerate(g4) if k != 3] + [(39, -28), (351, -252)]
v4 = exact_scaled(g4_split)
print(f"G4 (step-split, n=5->6, d={closed_depth(g4)}->{closed_depth(g4_split)}): base={b4}, split={v4}, ratio={v4/b4} ({float(v4/b4):.6f})")

# G5: Simultaneous P1 factorization at n=7
g5 = [(-104, 47), (112, -123), (-98, -32), (-130, 223), (-140, 87), (82, -183), (278, -19)]
b5 = exact_scaled(g5)
p5 = b5 / 6
thresh5 = Fraction(6, 5) * p5
ord5 = angle_order(g5)
best_both5 = Fraction(0)
for k in range(7):
    i, j = ord5[k], ord5[(k+1)%7]
    pa = adj_simple_prob(g5, i, j)
    pc = exact_scaled(contract_pair(g5, i, j)) / 5
    rI = pa / thresh5
    rII = pc / pa if pa > 0 else Fraction(999)
    mb = min(rI, rII)
    if mb > best_both5: best_both5 = mb
print(f"G5 (P1-both, n=7, d={closed_depth(g5)}): base={b5}, max_min(rI,rII)={best_both5} ({float(best_both5):.6f})")

# G6: Undeduplicated M2 (sum_conv > 2) at n=8, d=2 (wide-angle split-giant tilt=50)
m = 6
fan = [(int(round(10 * (k - (m - 1) / 2.0))), 1000 + k) for k in range(m)]
sx, sy = sum(p[0] for p in fan), sum(p[1] for p in fan)
u1 = (-sx // 2 + 50, -sy // 2)
u2 = (-sx - u1[0], -sy - u1[1])
g6 = fan + [u1, u2]
d6, mks6 = min_depth_markings(g6)
best_sc6 = max(mark_stats(g6, M)["scaled_sum_conv"] for M in mks6)
print(f"G6 (M2 sum_conv, n=8, d={d6}): steps={g6}")
print(f"   base={exact_scaled(g6)}, max (n-1)sum_conv={best_sc6} ({float(best_sc6):.6f})")

# G7: Crossing-number ratio N0/(N0+N1) on s5_pent
g7 = [(10,0),(3,10),(-8,6),(-8,-6),(3,-10)]
h7 = crossing_hist(g7, 3)
print(f"G7 (N0/(N0+N1), n=5, d={closed_depth(g7)}): N0={h7[0]}, N1={h7[1]}, ratio={Fraction(h7[0], h7[0]+h7[1])} ({h7[0]/(h7[0]+h7[1]):.6f}) vs 2/(n-1)=1/2")

assert avg1 < b1
assert avg2 < b2
assert d3 == 2 and min(p2_3.values()) < b3
assert v4 > b4
assert best_both5 < 1
assert best_sc6 > 2
assert Fraction(h7[0], h7[0] + h7[1]) > Fraction(1, 2)
