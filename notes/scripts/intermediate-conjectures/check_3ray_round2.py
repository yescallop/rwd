"""Reproducible verification for Round 2: 3-Ray Same-Ray I1, SEP-3Ray, and Graveyard G8-G10."""
import ctypes
import itertools
import math
from fractions import Fraction
from rwd_lib import (
    _lib, _to_arrays, exact_scaled, exact_prob, contract_pair, adj_simple_prob
)

_lib.is_simple_walk.argtypes = [
    ctypes.c_int, ctypes.POINTER(ctypes.c_int64),
    ctypes.POINTER(ctypes.c_int64), ctypes.POINTER(ctypes.c_int)
]
_lib.is_simple_walk.restype = ctypes.c_int

def make_3ray(a, b, c):
    sa, sb, sc = sum(a), sum(b), sum(c)
    L = math.lcm(sa, sb, sc)
    pts = [(x * (L // sa), 0) for x in a]
    pts += [(0, y * (L // sb)) for y in b]
    pts += [(-z * (L // sc), -z * (L // sc)) for z in c]
    return pts

def compute_p_sep(a, b, c):
    s = make_3ray(a, b, c)
    r, m = len(a), len(b) + len(c)
    n = r + m
    _, sx, sy = _to_arrays(s)
    perm_arr = (ctypes.c_int * n)()
    total, sim = 0, 0
    a_perms = list(itertools.permutations(range(r)))
    gap_combos = list(itertools.combinations(range(m), r))
    for sig_tail in itertools.permutations(range(r + 1, n)):
        sig = (r,) + sig_tail
        for gaps in gap_combos:
            for ap in a_perms:
                idx, gi = 0, 0
                for k in range(m):
                    perm_arr[idx] = sig[k]; idx += 1
                    if gi < r and gaps[gi] == k:
                        perm_arr[idx] = ap[gi]; idx += 1; gi += 1
                total += 1
                if _lib.is_simple_walk(n, sx, sy, perm_arr):
                    sim += 1
    return Fraction(sim, total), sim, total

print("=== 1. PROVED IDENTITY: P(sim | i,j adj) == p(s/{i,j}) ON 3-RAY SAME-RAY PAIRS ===")
s_id = make_3ray([1, 3, 7], [2, 5, 11], [1, 4, 9])
for g in ([0, 1, 2], [3, 4, 5], [6, 7, 8]):
    for i_idx in range(3):
        for j_idx in range(i_idx + 1, 3):
            i, j = g[i_idx], g[j_idx]
            assert adj_simple_prob(s_id, i, j) == exact_scaled(contract_pair(s_id, i, j)) / 7
print("  Verified exact equality on all 9 same-ray pairs of (3,3,3).")

print("\n=== 2. PROVED r=m VANISHING & DEPTH-1 EXACTNESS OF SEP-3Ray ===")
p_rm, sim_rm, tot_rm = compute_p_sep([1, 2, 4, 8], [1, 3], [1, 5])
assert p_rm == 0
print(f"  r=m=4 (4,2,2): p_sep = {p_rm} ({sim_rm}/{tot_rm}) [exact 0]")
p_d1, sim_d1, tot_d1 = compute_p_sep([1, 2, 5], [1], [1, 3, 7])
assert p_d1 == Fraction(2 * (4 - 3), 4 * 3)
print(f"  depth-1 (3,1,3): p_sep = {p_d1} ({sim_d1}/{tot_d1}) == 2(m-r)/(m(m-1)) = 1/6 [exact]")

s_tied = make_3ray([1], [1, 1], [1, 1])
assert exact_prob(s_tied) == Fraction(1, 3)
assert compute_p_sep([1], [1, 1], [1, 1])[0] == Fraction(1, 3)
print("  Tied depth-one case (1,2,2): p = p_sep = 1/3 < 1/2 [exact]")

print("\n=== 3. SURVIVING: SAME-RAY I1 (MIN-RAY MIN/AVG/MAX) & SEP-3Ray ===")
# Tightest (3,3,3) witnesses from adversarial search
w_min = ([2871, 722, 1009], [601, 1012, 1012], [1007, 860, 1080])
s_w = make_3ray(*w_min)
base_w = exact_scaled(s_w)
r0_ratios = [exact_scaled(contract_pair(s_w, i, j)) / base_w for i in range(3) for j in range(i + 1, 3)]
assert min(r0_ratios) >= 1
print(f"  (3,3,3) tightest min-ray: base={base_w}, R0 min={min(r0_ratios)} ({float(min(r0_ratios)):.6f}), avg={sum(r0_ratios)/3} ({float(sum(r0_ratios)/3):.6f})")

p_s3, s3_sim, s3_tot = compute_p_sep([7, 1, 52], [888, 3], [4504, 1018])
assert p_s3 == Fraction(1, 6)
print(f"  SEP-3Ray sharp r=m-1 (3,2,2): p_sep = {p_s3} ({s3_sim}/{s3_tot}) == bound 1/6")

print("\n=== 4. ROUND-2 GRAVEYARD COUNTEREXAMPLES (G8, G9, G10) ===")
# G8: Fiberwise Same-Ray I1 & fiberwise orbit bound fail on (3,3,3) eq-p
s_g8 = make_3ray([100, 101, 102], [100, 103, 107], [100, 105, 111])
_, sx8, sy8 = _to_arrays(s_g8)
sig8 = (3, 4, 5, 8, 7, 6)  # (B, B, B, C, C, C)
perm_arr = (ctypes.c_int * 9)()
n_sim8, sum_t1_8 = 0, 0
for pp in itertools.permutations(range(1, 9), 3):
    used = [False] * 9
    for k in range(3):
        perm_arr[pp[k]] = k; used[pp[k]] = True
    oi = 0
    for k in range(9):
        if not used[k]:
            perm_arr[k] = sig8[oi]; oi += 1
    if _lib.is_simple_walk(9, sx8, sy8, perm_arr):
        n_sim8 += 1
        sp = sorted(pp)
        sum_t1_8 += sum(1 for k in range(2) if sp[k + 1] == sp[k] + 1)
assert Fraction(n_sim8, 336) > Fraction(1, 4) and Fraction(sum_t1_8, n_sim8) < Fraction(6, 7)
print(f"  G8 (3-ray fiberwise d=3): sig=(B,B,B,C,C,C) gives p_orb={Fraction(n_sim8, 336)} ({n_sim8}/336 > 84/336), E[T1|sig]={Fraction(sum_t1_8, n_sim8)} (< 6/7)")

# G9: Largest-ray contraction < 1 on (2,2,5) extreme
s_g9 = make_3ray([1, 10000], [1, 10001], [1, 2, 3, 4, 10000])
b9 = exact_scaled(s_g9)
r2_vals = [exact_scaled(contract_pair(s_g9, i, j)) / b9 for i in range(4, 9) for j in range(i + 1, 9)]
assert min(r2_vals) < 1 and sum(r2_vals) / len(r2_vals) < 1
assert max(r2_vals) == Fraction(42, 41) > 1
print(f"  G9 (largest-ray (2,2,5)): Ray 2 min={min(r2_vals)} ({float(min(r2_vals)):.5f}), avg={float(sum(r2_vals)/len(r2_vals)):.5f} (< 1), max={max(r2_vals)} (> 1)")

# G10: Unrestricted relative SEP-3Ray recurrence fails on (3,2,2)
a10, b10, c10 = [40, 50, 430], [18, 4], [2996, 26]
p10, _, _ = compute_p_sep(a10, b10, c10)
m10 = max(compute_p_sep([a10[k] for k in range(3) if k != i and k != j] + [a10[i] + a10[j]], b10, c10)[0]
          for i in range(3) for j in range(i + 1, 3))
assert p10 > Fraction(1, 2) * m10
print(f"  G10 (unrestricted SEP recurrence (3,2,2)): p_sep={p10} > (1/2)*max_merged={Fraction(1,2)*m10} (ratio {p10/(Fraction(1,2)*m10)})")
print("All Round 2 checks passed.")
