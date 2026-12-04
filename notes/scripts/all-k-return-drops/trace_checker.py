#!/usr/bin/env python3
"""Exact rational radial-homotopy trace checker and Theorem 2 charging verifier
for the extended forward-return count N_ext on reduced three-ray populations (3, k, k+2).

Zero external dependencies (Python 3 standard library only, exact fractions.Fraction arithmetic).
Usage:
    python3 trace_checker.py                  # Verify all fixtures in fixtures.json
    python3 trace_checker.py --verbose        # Also print detailed per-wall (cycle, perm) events
    python3 trace_checker.py --self-test      # Also run randomized verification of Theorem 2 injection
"""
from __future__ import annotations

import argparse
import json
import os
import random
from collections import defaultdict
from fractions import Fraction
from itertools import permutations
from typing import Dict, List, Tuple

PERMS6 = list(permutations([0, 1, 2]))
EVEN_PERMS = {(0, 1, 2), (1, 2, 0), (2, 0, 1)}
ODD_PERMS = {(0, 2, 1), (2, 1, 0), (1, 0, 2)}


def eval_cycle_next_exact(
    aF: List[Fraction],
    bF: List[Fraction],
    cF: List[Fraction],
    e1: int,
    e2: int,
    rot: int,
) -> Dict:
    """Evaluate exact N_ext(sigma) and all cutoffs on a single cycle sigma in O(B, C).

    Cycle convention:
      - C has length m = k + 2, indexed 0..m-1.
      - Gap g (0 <= g < m) lies immediately after C[g] and before C[(g+1) % m].
      - Empty gaps (C -> C transitions) are e1 < e2.
      - The k non-empty gaps (in cyclic order 0..m-1 excluding {e1, e2}) receive
        B[0], B[1], ..., B[k-1] starting at ne_gaps[rot].
    """
    k = len(bF)
    m = len(cF)
    ne_gaps = [g for g in range(m) if g != e1 and g != e2]
    b_at: Dict[int, Tuple[int, Fraction]] = {}
    for j in range(k):
        g = ne_gaps[(rot + j) % k]
        b_at[g] = (j, bF[j])

    v = Fraction(0)
    v_gap = [Fraction(0)] * m
    v_peak: Dict[int, Fraction] = {}
    for g in range(m):
        v -= cF[g]
        v_gap[g] = v
        if g in b_at:
            v += b_at[g][1]
            v_peak[g] = v

    # Global maximum peak (must be unique for generic parameters)
    vmax = max(v_peak.values())
    max_gaps = [g for g, val in v_peak.items() if val == vmax]
    assert len(max_gaps) == 1, f"Tie at global max: {max_gaps}"
    gmax = max_gaps[0]
    b_max = b_at[gmax][0]

    # Order the two empty gaps cyclically after gmax
    d1 = (e1 - gmax) % m
    d2 = (e2 - gmax) % m
    g1, g2 = (e1, e2) if d1 < d2 else (e2, e1)
    vg1, vg2 = v_gap[g1], v_gap[g2]
    assert vg1 != vg2, f"Empty-gap tie: v(g1)==v(g2) at g1={g1}, g2={g2}"

    # C1 = C-sum on gamma1 = (gmax -> g1]
    C1 = Fraction(0)
    g = (gmax + 1) % m
    while True:
        C1 += cF[g]
        if g == g1:
            break
        g = (g + 1) % m

    # C2_fwd on gamma2 = (g1 -> g2)
    C2_fwd = None  # None represents +infinity
    acc = Fraction(0)
    g = (g1 + 1) % m
    while g != g2:
        acc += cF[g]
        if g in v_peak:
            assert v_peak[g] != vg1, f"Tie on gamma2 peak {g} with vg1"
            if v_peak[g] > vg1:
                C2_fwd = acc
                break
        g = (g + 1) % m

    # C3_fwd and s_first on gamma3 = (g2 -> gmax]
    C3_fwd = None
    c_pre_g1 = None
    acc = Fraction(0)
    g = (g2 + 1) % m
    while True:
        acc += cF[g]
        if g in v_peak:
            if g != gmax:
                assert v_peak[g] != vg2, f"Tie on gamma3 peak {g} with vg2"
                if vg2 < vg1:
                    assert v_peak[g] != vg1, f"Tie on gamma3 peak {g} with vg1"
            if C3_fwd is None and v_peak[g] > vg2:
                C3_fwd = acc
            if vg2 < vg1 and c_pre_g1 is None and v_peak[g] > vg1:
                c_pre_g1 = acc
        if g == gmax:
            C3_tot = acc
            break
        g = (g + 1) % m

    if vg2 < vg1:
        assert c_pre_g1 is not None
        C1_ext = C1 + (C3_tot - c_pre_g1)
    else:
        C1_ext = C1

    surviving = set()
    for p in PERMS6:
        x, y, z = aF[p[0]], aF[p[1]], aF[p[2]]
        assert x != C1_ext, f"Tie x == C1_ext"
        if C2_fwd is not None:
            assert y != C2_fwd, f"Tie y == C2_fwd"
        if C3_fwd is not None:
            assert z != C3_fwd, f"Tie z == C3_fwd"
        if x > C1_ext and (C2_fwd is None or y < C2_fwd) and (C3_fwd is None or z < C3_fwd):
            surviving.add(p)

    even_cnt = sum(1 for p in surviving if p in EVEN_PERMS)
    odd_cnt = sum(1 for p in surviving if p in ODD_PERMS)
    return {
        "surviving": surviving,
        "even": even_cnt,
        "odd": odd_cnt,
        "b_max": b_max,
        "gmax": gmax,
        "g1": g1,
        "g2": g2,
        "C1_ext": C1_ext,
        "C2_fwd": C2_fwd,
        "C3_fwd": C3_fwd,
    }


def eval_orbit_exact(aF: List[Fraction], bF: List[Fraction], cF: List[Fraction]) -> Dict[Tuple[int, int, int], Dict]:
    """Evaluate exact N_ext on every cycle in O(B, C)."""
    k = len(bF)
    m = len(cF)
    res = {}
    for e1 in range(m):
        for e2 in range(e1 + 1, m):
            for rot in range(k):
                res[(e1, e2, rot)] = eval_cycle_next_exact(aF, bF, cF, e1, e2, rot)
    return res


def enumerate_walls_exact(bF: List[Fraction], cF: List[Fraction]) -> Dict[Fraction, List[Tuple[int, int, int, int, int]]]:
    """Enumerate all candidate radial homotopy walls t * B(S) = C(T) in (0, 1),
    where S subseteq {1, ..., k-1} is a contiguous arc (length 1..k-1),
    T is a contiguous cyclic arc of C of length |S| + r with r in {0, 1, 2} and |T| <= k+1.
    Returns dict mapping exact Fraction t_w -> sorted list of (r, s_start, s_len, t_start, t_len).
    """
    k = len(bF)
    m = len(cF)
    walls: Dict[Fraction, List[Tuple[int, int, int, int, int]]] = defaultdict(list)
    for s_start in range(1, k):
        b_acc = Fraction(0)
        for s_len in range(1, k - s_start + 1):
            b_acc += bF[s_start + s_len - 1]
            for r in (0, 1, 2):
                t_len = s_len + r
                if t_len >= m:
                    continue
                for t_start in range(m):
                    c_acc = sum(cF[(t_start + j) % m] for j in range(t_len))
                    tw = c_acc / b_acc
                    if 0 < tw < 1:
                        walls[tw].append((r, s_start, s_len, t_start, t_len))
    for tw in walls:
        walls[tw].sort()
    return dict(sorted(walls.items()))


def trace_radial_homotopy(A: List[int], B: List[int], C: List[int], verbose: bool = False) -> Dict:
    """Run an exact rational radial homotopy trace from dominant b0 (t -> 0+) to target B (t = 1).
    Groups all simultaneous walls at identical Fraction t_w before computing orbit totals.
    Tracks total, even-parity, and odd-parity counts across every wall.
    """
    sA, sB, sC = sum(A), sum(B), sum(C)
    aF = [Fraction(x, sA) for x in A]
    bF = [Fraction(x, sB) for x in B]
    cF = [Fraction(x, sC) for x in C]
    k = len(bF)
    m = len(cF)
    assert m == k + 2
    assert bF[0] == max(bF), "B[0] must be max(B) for radial homotopy"

    def B_at(t: Fraction) -> List[Fraction]:
        return [Fraction(1) - t * (Fraction(1) - bF[0])] + [t * bF[j] for j in range(1, k)]

    walls = enumerate_walls_exact(bF, cF)
    ts = list(walls.keys())
    # Sample midpoints strictly between consecutive walls (and before first / after last)
    if not ts:
        sample_ts = [Fraction(1, 2), Fraction(1)]
    else:
        sample_ts = [ts[0] / 2]
        for idx in range(len(ts) - 1):
            sample_ts.append((ts[idx] + ts[idx + 1]) / 2)
        sample_ts.append(Fraction(1))

    orbit_states = [eval_orbit_exact(aF, B_at(t), cF) for t in sample_ts]
    totals = [sum(len(d["surviving"]) for d in st.values()) for st in orbit_states]
    evens = [sum(d["even"] for d in st.values()) for st in orbit_states]
    odds = [sum(d["odd"] for d in st.values()) for st in orbit_states]

    expected_start = 2 * k * (m * (m - 1) // 2)
    assert totals[0] == expected_start, f"Start {totals[0]} != 2|O|={expected_start}"

    gains_by_r: Dict[str, int] = defaultdict(int)
    gain_sites = {}
    losses_by_r: Dict[str, int] = defaultdict(int)
    gain_events = []
    shared_walls = 0
    zero_net_swap_walls = 0
    checked_parity_flips = 0
    max_cycle_overshoot = 0

    for idx, tw in enumerate(ts):
        winfo = walls[tw]
        if len(winfo) > 1:
            shared_walls += 1
        rs = tuple(sorted(set(w[0] for w in winfo)))
        r_key = str(rs[0]) if len(rs) == 1 else str(rs)
        bef_orb = orbit_states[idx]
        aft_orb = orbit_states[idx + 1]

        cyc_gains = []
        cyc_losses = []
        g_cnt = l_cnt = 0
        cycle_swaps = 0
        for cyc, bef in bef_orb.items():
            aft = aft_orb[cyc]
            if len(winfo) == 1 and rs == (1,) and bef["gmax"] != aft["gmax"]:
                assert aft["surviving"] == {(x, z, y) for x, y, z in bef["surviving"]}
                checked_parity_flips += bool(bef["surviving"])
            gp = sorted(aft["surviving"] - bef["surviving"])
            lp = sorted(bef["surviving"] - aft["surviving"])
            if len(aft["surviving"]) == len(bef["surviving"]) and (gp or lp):
                cycle_swaps += 1
                continue
            if gp:
                g_cnt += len(gp)
                cyc_gains.append((cyc, gp, bef, aft))
            if lp:
                l_cnt += len(lp)
                cyc_losses.append((cyc, lp, bef, aft))
        if g_cnt:
            gains_by_r[r_key] += g_cnt
            gain_sites[tw] = (winfo, [(bef["b_max"], len(gp)) for _, gp, bef, _ in cyc_gains])
        if l_cnt:
            losses_by_r[r_key] += l_cnt
        if cycle_swaps > 0:
            zero_net_swap_walls += 1
        if g_cnt > 0 or (verbose and (l_cnt > 0 or evens[idx + 1] != evens[idx])):
            gain_events.append((tw, winfo, totals[idx], totals[idx + 1], evens[idx], evens[idx + 1], cyc_gains, cyc_losses))
        if verbose and (g_cnt > 0 or l_cnt > 0 or evens[idx + 1] != evens[idx]):
            print(
                f"  t={tw} ({float(tw):.5f}) r={r_key} walls={len(winfo)}: "
                f"tot {totals[idx]}->{totals[idx+1]} (even {evens[idx]}->{evens[idx+1]}, odd {odds[idx]}->{odds[idx+1]}) "
                f"[+{g_cnt}/-{l_cnt}]"
            )
            for cyc, gp, bef, aft in cyc_gains[:4]:
                print(f"    GAIN cyc={cyc} bmax={bef['b_max']}->{aft['b_max']} perms={gp}")

    for cyc in orbit_states[0]:
        diff = len(orbit_states[-1][cyc]["surviving"]) - len(orbit_states[0][cyc]["surviving"])
        if diff > max_cycle_overshoot:
            max_cycle_overshoot = diff

    return {
        "k": k,
        "target": expected_start,
        "start": totals[0],
        "max": max(totals),
        "end": totals[-1],
        "start_even": evens[0],
        "end_even": evens[-1],
        "start_odd": odds[0],
        "end_odd": odds[-1],
        "n_walls": len(ts),
        "shared_walls": shared_walls,
        "zero_net_swap_walls": zero_net_swap_walls,
        "checked_parity_flips": checked_parity_flips,
        "max_cycle_overshoot": max_cycle_overshoot,
        "gains_by_r": dict(gains_by_r),
        "losses_by_r": dict(losses_by_r),
        "gain_sites": gain_sites,
        "n_gain_events": sum(1 for e in gain_events if e[6]),
    }


def two_large_b_delta(A, B, C):
    """Evaluate the cumulative return-drop formula independently of wall tracing."""
    a, b, c = [[Fraction(x, sum(v)) for x in v] for v in (A, B, C)]
    k = len(b)
    m = k + 2
    assert b[0] == max(b) and b[0] > b[1] and sum(b[2:]) < min(c)

    def count(test):
        return sum(test(x, y, z) for x, y, z in permutations(a))

    delta = 0
    for g in range(m):
        c0, c1, c2 = (c[(g - i) % m] for i in range(3))
        w3 = 1 - c0 - c1 - c2
        if b[1] > c0:
            delta -= count(lambda x, y, z: x > c2 and c0 < z < c0 + w3)
        if b[1] > c0 + c1:
            delta -= count(lambda x, y, z: c2 < x < c2 + w3 and z < c0)
        for q in range(1, k):
            u2 = sum(c[(g + j) % m] for j in range(1, q + 1))
            v3 = 1 - c0 - c1 - u2
            if b[1] > c0:
                delta -= count(lambda x, y, z: x > c1 and y > c0 and z < v3)
            if sum(b[1:q+1]) > 1 - v3:
                delta += count(lambda x, y, z: x > u2 and y > v3 and z < c0)
            u1 = c0
            for d in range(1, k - q + 1):
                added = c[(g - d) % m]
                u3 = 1 - u1 - added - u2
                if sum(b[1:d+1]) > u1 + added:
                    delta += count(lambda x, y, z: u1 < x < u1 + added and z < u3)
                if sum(b[1:d+q]) > 1 - u3:
                    delta += count(lambda x, y, z: x > u1 and u3 < z < u3 + added)
                u1 += added
    return delta


def verify_theorem2_injection(A: List[int], B: List[int], C: List[int]) -> Dict:
    """Verify the 4-branch multiplicity-1 charging injection Phi of Theorem 2
    in the Single-Step r=1 Two-Large-B Regime:
      sum(B[2:]) < min(C),  B[1] + B[2] < min_i (C[i] + C[i+1] + C[i+2]),  B[1] < B[0].
    Uses exact Fraction arithmetic.
    """
    sA, sB, sC = sum(A), sum(B), sum(C)
    aF = [Fraction(x, sA) for x in A]
    bF = [Fraction(x, sB) for x in B]
    cF = [Fraction(x, sC) for x in C]
    k = len(bF)
    m = len(cF)
    assert len(set(aF)) == 3, "Generic distinct A required"
    assert bF[1] < bF[0]
    if k > 2:
        assert sum(bF[2:]) < min(cF), "Fails Two-Large-B condition sum(B[2:]) < min(C)"
    b12 = bF[1] + (bF[2] if k > 2 else Fraction(0))
    for i in range(m):
        assert b12 < cF[i] + cF[(i + 1) % m] + cF[(i + 2) % m], "Fails Single-Step r=1 condition"

    def Csum(a: int, length: int) -> Fraction:
        return sum((cF[(a + j) % m] for j in range(length)), Fraction(0))

    # Build exact cumulative active loss set L0 U M0 U M1
    losses = set()
    for g1 in range(m):
        cg1 = cF[g1]
        cg1_m1 = cF[(g1 - 1) % m]
        cg1_m2 = cF[(g1 - 2) % m]
        if bF[1] > cg1:
            for q in range(1, k):
                g2 = (g1 + q) % m
                V2 = Csum(g1 + 1, q)
                V3 = Fraction(1) - cg1_m1 - cg1 - V2
                for p in PERMS6:
                    x, y, z = aF[p[0]], aF[p[1]], aF[p[2]]
                    if x > cg1_m1 and y > cg1 and z < V3:
                        losses.add(("L0", g1, g2, p))
            W3 = Fraction(1) - cg1_m2 - cg1_m1 - cg1
            for p in PERMS6:
                x, y, z = aF[p[0]], aF[p[1]], aF[p[2]]
                if x > cg1_m2 and cg1 < z < cg1 + W3:
                    losses.add(("M0", g1, p))
        if bF[1] > cg1_m1 + cg1:
            W3 = Fraction(1) - cg1_m2 - cg1_m1 - cg1
            for p in PERMS6:
                x, y, z = aF[p[0]], aF[p[1]], aF[p[2]]
                if cg1_m2 < x < cg1_m2 + W3 and z < cg1:
                    losses.add(("M1", g1, p))

    # Build exact cumulative active gain set G1 (d=1 only)
    gains = []
    for g1 in range(m):
        cg1 = cF[g1]
        cg1_m1 = cF[(g1 - 1) % m]
        if bF[1] > cg1_m1 + cg1:
            for q in range(1, k):
                g2 = (g1 + q) % m
                U2 = Csum(g1 + 1, q)
                U3 = Fraction(1) - cg1_m1 - cg1 - U2
                for p in PERMS6:
                    x, y, z = aF[p[0]], aF[p[1]], aF[p[2]]
                    if cg1 < x < cg1_m1 + cg1 and z < U3:
                        gains.append((g1, g2, p))

    used = {}
    branch_counts = defaultdict(int)
    for g in gains:
        g1, g2, p = g
        p0, p1, p2 = p
        x, y, z = aF[p0], aF[p1], aF[p2]
        cg1 = cF[g1]
        cg1_m1 = cF[(g1 - 1) % m]
        cg1_p1 = cF[(g1 + 1) % m]
        q = (g2 - g1) % m
        if y > cg1_m1:
            dst = ("L0", g1, g2, (p1, p0, p2))
            branch = "B1_L0_swap"
        else:
            assert q == 1, f"Theorem 2 violation: y < c_{{g1-1}} with q={q} >= 2"
            if z > cg1 + cg1_p1:
                dst = ("L0", (g1 + 1) % m, (g1 - 2) % m, (p0, p2, p1))
                branch = "B2_L0_shift"
            elif z < cg1:
                dst = ("M1", g1, (p0, p1, p2))
                branch = "B3_M1"
            else:
                dst = ("M0", g1, (p0, p1, p2))
                branch = "B4_M0"
        assert dst in losses, f"Target {dst} not in active losses for gain {g} ({branch})"
        assert dst not in used, f"Collision at {dst}: {used[dst]} vs {(g, branch)}"
        used[dst] = (g, branch)
        branch_counts[branch] += 1

    return {
        "n_gains": len(gains),
        "n_losses": len(losses),
        "collisions": 0,
        "uncovered": 0,
        "branches": dict(branch_counts),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Exact rational homotopy trace & charging checker")
    parser.add_argument("--fixtures", default=os.path.join(os.path.dirname(__file__), "fixtures.json"))
    parser.add_argument("--verbose", action="store_true")
    parser.add_argument("--self-test", action="store_true", help="Run randomized exact formula and injection checks")
    args = parser.parse_args()

    with open(args.fixtures, "r", encoding="utf-8") as f:
        fixtures = json.load(f)

    print(f"Loaded {len(fixtures)} exact fixtures from {os.path.basename(args.fixtures)}")
    for fx in fixtures:
        name = fx["name"]
        A, B, C = fx["A"], fx["B"], fx["C"]
        if args.verbose:
            print(f"\n--- {name} ---")
        st = trace_radial_homotopy(A, B, C, verbose=args.verbose)
        exp = fx.get("expected", {})
        for key in ("start", "max", "end", "n_walls", "shared_walls", "zero_net_swap_walls"):
            if key in exp:
                assert st[key] == exp[key], f"{name}: {key} got {st[key]}, expected {exp[key]}"
        assert st["max"] <= st["target"], f"{name}: EXCEEDED 2|O|! {st['max']} > {st['target']}"
        if Fraction(sum(B[2:]), sum(B)) < Fraction(min(C), sum(C)) and B[0] > B[1]:
            assert two_large_b_delta(A, B, C) == st["end"] - st["start"], name
        if fx.get("verify_obstruction2"):
            for t, b_label, site in [(Fraction(7, 10), 1, (1, 1, 1, 1, 2)),
                                     (Fraction(119, 145), 2, (1, 2, 1, 1, 2))]:
                walls, gains = st["gain_sites"][t]
                assert site in walls and sum(n for label, n in gains if label == b_label) == 4
        extra = ""
        if fx.get("verify_theorem2"):
            th2 = verify_theorem2_injection(A, B, C)
            assert th2["n_gains"] - th2["n_losses"] == st["end"] - st["start"]
            extra = f" | Thm2 Phi: {th2['n_gains']} gains -> {th2['n_losses']} losses (0 coll, {th2['branches']})"
        if fx.get("verify_obstruction1"):
            # Verify local G1(0,2,1) + G1(1,2,2) = 12 vs L0(0,2) + L0(1,2) = 6
            g1_021 = sum(1 for p in PERMS6 if C[0] < A[p[0]] < C[4] + C[0] and A[p[2]] < C[3])
            g1_122 = sum(1 for p in PERMS6 if C[0] + C[1] < A[p[0]] < C[4] + C[0] + C[1] and A[p[2]] < C[3])
            l0_02 = sum(1 for p in PERMS6 if A[p[0]] > C[4] and A[p[1]] > C[0] and A[p[2]] < C[3])
            l0_12 = sum(1 for p in PERMS6 if A[p[0]] > C[0] and A[p[1]] > C[1] and A[p[2]] < C[3] + C[4])
            assert (g1_021, g1_122, l0_02, l0_12) == (6, 6, 0, 6)
            extra = f" | Obstruction1: G1(0,2,1)+G1(1,2,2)={g1_021}+{g1_122}=12 > L0(0,2)+L0(1,2)={l0_02}+{l0_12}=6"
        print(
            f"[PASS] {name} (k={st['k']}): {st['start']}->{st['end']} (max={st['max']}/{st['target']}), "
            f"walls={st['n_walls']} (shared={st['shared_walls']}, zero_net_swap={st['zero_net_swap_walls']}), "
            f"checked nonempty parity flips={st['checked_parity_flips']}, "
            f"gains={st['gains_by_r']}, losses={st['losses_by_r']}, max_cyc_up=+{st['max_cycle_overshoot']}{extra}"
        )

    if args.self_test:
        print("\nRunning randomized exact Fraction self-test of Theorem 2 injection Phi (k=2..6)...")
        rng = random.Random(20261204)
        for k in (2, 3, 4, 5, 6):
            m = k + 2
            tested = tot_g = 0
            for trial in range(150):
                A = [rng.randint(20, 950) for _ in range(3)]
                if len(set(A)) < 3:
                    continue
                C = [rng.randint(60, 350) for _ in range(m)]
                sC = sum(C)
                A = [a * sC for a in A]
                sA = sum(A)
                C = [c * (sA // sC) for c in C]
                cmin = min(C)
                bs = [max(1, cmin // (4 * k)) + j for j in range(k - 2)] if k > 2 else []
                if sum(bs) >= cmin:
                    continue
                min2 = min(C[i] + C[(i + 1) % m] for i in range(m))
                min3 = min(C[i] + C[(i + 1) % m] + C[(i + 2) % m] for i in range(m))
                b2 = bs[0] if bs else 0
                lo, hi = min2 + 1, min(min3 - b2 - 1, (sum(C) - sum(bs)) // 2 - 1)
                if lo >= hi:
                    continue
                b1 = rng.randint(lo, hi)
                B = [sum(C) - sum(bs) - b1, b1] + bs
                th2 = verify_theorem2_injection(A, B, C)
                tested += 1
                tot_g += th2["n_gains"]
            print(f"  [PASS] Theorem 2 self-test k={k}: {tested} exact instances, {tot_g} gains, 0 collisions, 0 uncovered")

        rng = random.Random(20261204)
        for k in range(2, 8):
            tested = 0
            for _ in range(150):
                A = [rng.randint(1, 2000) for _ in range(3)]
                C = [rng.randint(50, 500) for _ in range(k + 2)]
                tail = [rng.randint(1, (min(C) - 1) // (k - 2)) for _ in range(k - 2)]
                b1 = rng.randint(1, (sum(C) - sum(tail) - 1) // 2)
                B = [sum(C) - sum(tail) - b1, b1, *tail]
                weights = [[Fraction(x, sum(v)) for x in v] for v in (A, B, C)]
                try:
                    states = eval_orbit_exact(*weights)
                except AssertionError as error:
                    if "tie" not in str(error).lower():
                        raise
                    continue
                actual = sum(len(state["surviving"]) for state in states.values())
                assert actual - k * (k + 2) * (k + 1) == two_large_b_delta(A, B, C)
                tested += 1
            print(f"  [PASS] Two-large-B formula k={k}: {tested} generic endpoint instances")

    print("\nALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
