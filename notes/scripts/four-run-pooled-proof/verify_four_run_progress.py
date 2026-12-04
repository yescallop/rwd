"""Self-contained pure-Python exact verification suite for the (3, 4, 6) four-run
homotopy transition samples, the no-(r>=1)-wall region, and N_ext / N_ext_even
witnesses.

Zero external dependencies (Python 3 standard library only). Run:
    python3 notes/scripts/four-run-pooled-proof/verify_four_run_progress.py
"""
from __future__ import annotations

import random
from fractions import Fraction
from itertools import combinations, permutations
from math import lcm


def eval_next_per_cycle(A, B, C, k):
    """Exact rational/integer evaluation of N_ext and N_ext_even on every cycle of O(B, C)."""
    sA, sB, sC = sum(A), sum(B), sum(C)
    L = lcm(sA, sB, sC)
    a = [x * (L // sA) for x in A]
    b = [x * (L // sB) for x in B]
    c = [x * (L // sC) for x in C]
    S = L
    mC = k + 2
    out = {}
    for e1, e2 in combinations(range(mC), 2):
        b_gaps = [g for g in range(mC) if g != e1 and g != e2]
        for rot in range(k):
            b_at = {b_gaps[(rot + t) % k]: t for t in range(k)}
            v = 0
            vb = {}
            for g in range(mC):
                v -= c[g]
                if g in b_at:
                    v += b[b_at[g]]
                    vb[g] = v
            g_ba = max(vb, key=lambda g: vb[g])
            g1, g2 = [g for d in range(1, mC) for g in [(g_ba + d) % mC] if g in (e1, e2)]
            v = Sc = 0
            arc = 1
            C2_fwd = 2 * S
            C3_fwd = 2 * S
            first_g1_g3 = None
            for d in range(1, mC):
                g = (g_ba + d) % mC
                v -= c[g]
                Sc += c[g]
                if g == g1:
                    v_g1, C1, arc = v, Sc, 2
                elif g == g2:
                    v_g2, C12, arc = v, Sc, 3
                else:
                    v0 = v
                    v += b[b_at[g]]
                    if arc == 2 and v0 <= v_g1 <= v:
                        C2_fwd = min(C2_fwd, Sc - C1)
                    if arc == 3 and v0 <= v_g2 <= v:
                        C3_fwd = min(C3_fwd, Sc - C12)
                    if arc == 3 and v_g2 < v_g1 and first_g1_g3 is None and v0 <= v_g1 <= v:
                        first_g1_g3 = Sc
            C3 = S - C12
            C3_fwd = min(C3_fwd, C3)
            if v_g2 < v_g1 and first_g1_g3 is None:
                first_g1_g3 = S
            C1_ext = C1 + ((S - first_g1_g3) if v_g2 < v_g1 else 0)
            cnt_all = 0
            cnt_even = 0
            for p in permutations((0, 1, 2)):
                if a[p[0]] > C1_ext and a[p[1]] < C2_fwd and a[p[2]] < C3_fwd:
                    cnt_all += 1
                    if p in ((0, 1, 2), (1, 2, 0), (2, 0, 1)):
                        cnt_even += 1
            out[(e1, e2, rot)] = (cnt_all, cnt_even, g_ba, b_at[g_ba], v_g1, v_g2)
    return out


# ---------------------------------------------------------------------------
# 1. Check N_ext and N_ext_even on key exact witnesses (015 3-thresh & 013 F5)
# ---------------------------------------------------------------------------
def check_key_witnesses():
    # 015 3-thresh=61 witness at k=4
    A4 = [98075613, 882163064, 19761323]
    B4 = [128435157, 60527286, 31478580, 779558977]
    C4 = [370652074, 132725296, 104638526, 98340407, 88600757, 205042940]
    res4 = eval_next_per_cycle(A4, B4, C4, 4)
    tot4_all = sum(v[0] for v in res4.values())
    tot4_even = sum(v[1] for v in res4.values())
    assert tot4_all == 116 <= 120 and tot4_even == 59 <= 60

    # 013 F5 witness at k=3
    A3 = [5110442, 30884410, 9964005148]
    B3 = [9952894623, 37161228, 9944149]
    C3 = [2555811687, 7061208254, 33912231, 15226596, 333841232]
    res3 = eval_next_per_cycle(A3, B3, C3, 3)
    tot3_all = sum(v[0] for v in res3.values())
    tot3_even = sum(v[1] for v in res3.values())
    assert tot3_all == 57 <= 60 and tot3_even == 29 <= 30

    print(f"[PASS] 1. Key witnesses: 015 3-thresh=61 witness gives N_ext={tot4_all}/120, "
          f"N_ext_even={tot4_even}/60; 013 F5 witness gives N_ext={tot3_all}/60, N_ext_even={tot3_even}/30.")


# ---------------------------------------------------------------------------
# 2. Exact wall-by-wall check of Theorem 1 (peak-flip & v(g1)=v(g2) invariance)
#    and Theorem 2 (zero positive jumps while b0 == g_max)
# ---------------------------------------------------------------------------
def check_homotopy_theorems():
    rng = random.Random(20261204)
    k, mC = 4, 6
    peak_flip_nonzero = 0
    vg_tie_nonzero = 0
    pos_while_b0_max = 0
    total_walls_checked = 0
    positive_jumps = {0: 0, 1: 0, 2: 0}

    for _ in range(25):
        A = [rng.randint(10, 1000) for _ in range(3)]
        B = [rng.randint(10, 1000) for _ in range(k)]
        C = [rng.randint(10, 1000) for _ in range(mC)]
        bi = max(range(k), key=lambda i: B[i])
        B = B[bi:] + B[:bi]
        sB, sC = sum(B), sum(C)
        bF = [Fraction(x, sB) for x in B]
        cF = [Fraction(x, sC) for x in C]

        walls = []
        for s_len in range(1, k):
            for s_start in range(1, k - s_len + 1):
                bS = sum(bF[s_start : s_start + s_len])
                for r in (0, 1, 2):
                    t_len = s_len + r
                    if t_len >= mC:
                        continue
                    for t_start in range(mC):
                        cT = sum(cF[(t_start + d) % mC] for d in range(t_len))
                        tw = cT / bS
                        if 0 < tw < 1:
                            walls.append((tw, r))
        walls.sort()

        def eval_at_t(t_val: Fraction):
            bt = [1 - t_val * (1 - bF[0])] + [t_val * bF[j] for j in range(1, k)]
            den = lcm(*(x.denominator for x in bt))
            Bi = [int(x * den) for x in bt]
            return eval_next_per_cycle(A, Bi, C, k)

        for i, (tw, r) in enumerate(walls):
            prev_t = walls[i - 1][0] if i > 0 else Fraction(0)
            next_t = walls[i + 1][0] if i + 1 < len(walls) else Fraction(1)
            if tw == prev_t or tw == next_t:
                continue  # skip coincident non-generic wall
            r_bef = eval_at_t((prev_t + tw) / 2)
            r_aft = eval_at_t((tw + next_t) / 2)
            total_walls_checked += 1
            for key in r_bef:
                c1, even1, g1, b1, vg1_1, vg2_1 = r_bef[key]
                c2, even2, g2, b2, vg1_2, vg2_2 = r_aft[key]
                if g1 != g2 and c1 != c2:
                    peak_flip_nonzero += 1
                if g1 == g2 and (vg1_1 < vg2_1) != (vg1_2 < vg2_2) and c1 != c2:
                    vg_tie_nonzero += 1
                if g1 != g2 and r != 1:
                    assert even1 == even2
                if g1 == g2 and (vg1_1 < vg2_1) != (vg1_2 < vg2_2):
                    assert even1 == even2
                if r == 0:
                    assert even2 <= even1
                if c2 > c1:
                    positive_jumps[r] += 1
                if b1 == 0 and b2 == 0 and (c2 > c1 or even2 > even1):
                    pos_while_b0_max += 1

    assert positive_jumps[0] == 0
    assert peak_flip_nonzero == 0
    assert vg_tie_nonzero == 0
    assert pos_while_b0_max == 0
    print(f"[PASS] 2. Homotopy transition checks across {total_walls_checked} exact rational walls at k=4: "
          f"0 nonzero peak-flip jumps (all r=0,1,2), 0 nonzero v(g1)=v(g2) jumps, "
          f"0 positive jumps while b0 == g_max. Positive jumps by r: {positive_jumps}.")


# ---------------------------------------------------------------------------
# 3. Verify Theorem 3 (No-(r>=1)-Wall certified region) including strictly
#    outside Theorem 3 of 013 (all three smaller B's > c_(1))
# ---------------------------------------------------------------------------
def check_no_r1_region():
    # Explicit witness with ALL THREE smaller B's strictly larger than c_(1), yet inside No-(r>=1)-Wall region!
    # C = [50, 120, 140, 180, 240, 270] (sum=1000):
    #   c_(1) = 50, c_(1)+c_(2) = 170, c_(1)+c_(2)+c_(3) = 310, c_(1)+..+c_(4) = 490 (so b_(4) > 510).
    # Take B = [600, 110, 130, 160] (sum=1000):
    #   ALL THREE smaller B's (110, 130, 160) > c_(1) = 50 (far outside Theorem 3 of 013!),
    #   yet b_(3)=160 < 170, b_(2)+b_(3)=290 < 310, b_(1)+b_(2)+b_(3)=400 < 490!
    A = [211, 337, 452]
    B = [600, 110, 130, 160]
    C = [50, 120, 140, 180, 240, 270]
    res = eval_next_per_cycle(A, B, C, 4)
    tot_all = sum(v[0] for v in res.values())
    tot_even = sum(v[1] for v in res.values())
    assert tot_all == 90 and tot_even == 45

    # Also check 100 random instances in the No-(r>=1)-Wall region at k=4
    rng = random.Random(777)
    checked = 0
    while checked < 100:
        B_r = [rng.randint(10, 1000) for _ in range(4)]
        C_r = [rng.randint(10, 1000) for _ in range(6)]
        sB, sC = sum(B_r), sum(C_r)
        bn = [Fraction(x, sB) for x in B_r]
        cn = [Fraction(x, sC) for x in C_r]
        bi = max(range(4), key=lambda i: bn[i])
        bn = bn[bi:] + bn[:bi]
        B_r = B_r[bi:] + B_r[:bi]
        c_min2 = min(cn[i] + cn[(i + 1) % 6] for i in range(6))
        c_min3 = min(cn[i] + cn[(i + 1) % 6] + cn[(i + 2) % 6] for i in range(6))
        c_min4 = min(cn[i] + cn[(i + 1) % 6] + cn[(i + 2) % 6] + cn[(i + 3) % 6] for i in range(6))
        if max(bn[1], bn[2], bn[3]) < c_min2 and max(bn[1] + bn[2], bn[2] + bn[3]) < c_min3 and (bn[1] + bn[2] + bn[3]) < c_min4:
            A_r = [rng.randint(10, 1000) for _ in range(3)]
            r_out = eval_next_per_cycle(A_r, B_r, C_r, 4)
            assert sum(v[0] for v in r_out.values()) <= 120
            assert sum(v[1] for v in r_out.values()) <= 60
            checked += 1

    print(f"[PASS] 3. No-(r>=1)-Wall certified region verified: explicit witness with all 3 smaller B's > c_(1) "
          f"gives N_ext={tot_all}/120, N_ext_even={tot_even}/60; 100 random instances all <= 120 and <= 60.")


if __name__ == "__main__":
    check_key_witnesses()
    check_homotopy_theorems()
    check_no_r1_region()
    print("\nALL FOUR-RUN HOMOTOPY & CERTIFIED-REGION CHECKS PASSED.")
