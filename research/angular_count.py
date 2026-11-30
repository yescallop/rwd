"""Exact finite checks for the turning and forbidden-middle conditions.

Run python research/angular_count.py.  Pass --full-seven for a second count
of all seven-step assignments without pruning.
"""

import argparse
from functools import reduce
from itertools import combinations, permutations, product
from math import lcm
from operator import and_

if not __debug__:
    raise RuntimeError("Verification requires enabled assertions. Run without -O.")


def angular_systems(n):
    """Positive rays at integer slots of the 2n-gon, one per antipodal pair."""
    seen = set()
    for signs in product((0, 1), repeat=n):
        rays = tuple(sorted(i + n * sign for i, sign in enumerate(signs)))
        gaps = tuple((rays[(i + 1) % n] - a) % (2 * n) for i, a in enumerate(rays))
        key = min(g[i:] + g[:i] for g in (gaps, gaps[::-1]) for i in range(n))
        left = [sum(0 < (b - a) % (2 * n) < n for b in rays) for a in rays]
        if any(min(count, n - 1 - count) < 3 for count in left):
            continue
        if key in seen:
            continue
        seen.add(key)
        yield rays


def candidates(rays):
    """Build turn-compatible dihedral representatives and their forbidden-middle masks."""
    n = len(rays)
    assert tuple(sorted(rays)) == rays and len({r % n for r in rays}) == n

    def jump(a, b):
        return (rays[b] - rays[a] + n) % (2 * n) - n

    orders = []
    for tail in permutations(range(1, n)):
        if tail[0] > tail[-1]:
            continue
        p = (0,) + tail
        if abs(sum(jump(a, b) for a, b in zip(p, p[1:] + p[:1]))) == 2 * n:
            orders.append(p)

    triples = [
        t
        for t in combinations(range(n), 3)
        if all(jump(a, b) > 0 for a, b in zip(t, t[1:] + t[:1]))
    ]
    # A set of orders is stored as an integer bit mask, bit i for orders[i].
    bad = {t: [0, 0, 0] for t in triples}
    for i, p in enumerate(orders):
        for j, b in enumerate(p):
            t = tuple(sorted((p[j - 1], b, p[(j + 1) % n])))
            if t in bad:
                bad[t][t.index(b)] |= 1 << i
    return orders, bad


def audit_orbits(n, representatives):
    """Check coverage without gap canonicalization or binary sign enumeration."""
    all_deep = set()
    for chosen in combinations(range(2 * n), n):
        if len({a % n for a in chosen}) < n:
            continue
        # Both open sides of every line containing one of the rays.
        for start in range(2 * n):
            if sum((start + j) % (2 * n) in chosen for j in range(1, n)) < 3:
                break
        else:
            all_deep.add(chosen)
    images = set()
    for rep in representatives:
        orbit = {
            tuple(sorted((s * a + r) % (2 * n) for a in rep))
            for s in (-1, 1)
            for r in range(2 * n)
        }
        assert not images.intersection(orbit)
        images.update(orbit)
    assert all_deep == images
    assert len(images) == {7: 2, 8: 32}[n]


def audit_incidence(rays, orders, bad):
    """Reconstruct the inputs to both pruners using integer rays and wrap crossings."""
    n = len(rays)
    vectors = [(1, a) if a < n else (-1, -(a % n)) for a in rays]

    def det(i, j):
        x, y = vectors[i]
        u, v = vectors[j]
        return x * v - y * u

    # One unoriented representative with the zero label first. Count how
    # many times the short turn crosses the angular cut at the first ray.
    checked = []
    for tail in permutations(range(1, n)):
        if tail >= tail[::-1]:
            continue
        p = (0,) + tail
        winding = sum(
            int(i > j and det(i, j) > 0) - int(i < j and det(i, j) < 0)
            for i, j in zip(p, p[1:] + p[:1])
        )
        if abs(winding) == 1:
            checked.append(p)
    assert checked == orders
    enclosing = [
        t
        for t in combinations(range(n), 3)
        if min(det(t[0], t[1]), det(t[1], t[2]), det(t[2], t[0])) > 0
    ]
    assert enclosing == list(bad)
    for t in enclosing:
        for middle, mask in zip(t, bad[t]):
            expected = 0
            for bit, p in enumerate(orders):
                j = p.index(middle)
                if {p[j - 1], middle, p[(j + 1) % n]} == set(t):
                    expected |= 1 << bit
            assert expected == mask


def certify(count, bad, target):
    """Certify a ceiling for every assignment using multiplicity-weighted losses."""
    full = (1 << count) - 1
    choices = sorted(
        bad.values(), key=lambda row: min(x.bit_count() for x in row), reverse=True
    )
    suffix_charges = [None] * len(choices)
    buckets = [full]
    for i in reversed(range(len(choices))):
        touches = choices[i][0] | choices[i][1] | choices[i][2]
        # buckets[h] contains orders touched by exactly h remaining triples.
        buckets = [
            (b & ~touches) | (c & touches) for b, c in zip(buckets + [0], [0] + buckets)
        ]
        while len(buckets) > 1 and not buckets[-1]:
            buckets.pop()
        denominator = lcm(*range(1, len(buckets)))
        weights = [
            [
                [
                    (bucket & mask, denominator // h)
                    for h, bucket in enumerate(buckets)
                    if h and bucket & mask
                ]
                for mask in row
            ]
            for row in choices[i:]
        ]
        suffix_charges[i] = denominator, weights

    nodes = 0

    def visit(i, alive):
        nonlocal nodes
        nodes += 1
        need = alive.bit_count() - target
        if need <= 0:
            return True
        if i == len(choices):
            return False
        denominator, weights = suffix_charges[i]
        charge = 0
        for row in weights:
            charge += min(
                sum((alive & mask).bit_count() * w for mask, w in pieces)
                for pieces in row
            )
            if charge > (need - 1) * denominator:
                return True
        return all(visit(i + 1, alive & ~mask) for mask in choices[i])

    return visit(0, full), nodes


def certify_disjoint(count, bad, ceiling):
    """Second eight-step check using disjoint losses and no fractional rounding."""
    rows = sorted(
        bad.values(), key=lambda row: min(x.bit_count() for x in row), reverse=True
    )
    exclusive = []
    for i in range(len(rows)):
        seen = repeated = 0
        for row in rows[i:]:
            touched = row[0] | row[1] | row[2]
            repeated |= seen & touched
            seen |= touched
        exclusive.append([[v & ~repeated for v in row] for row in rows[i:]])

    def visit(i, alive):
        need = alive.bit_count() - ceiling
        if need <= 0:
            return True
        if i == len(rows):
            return False
        losses = sum(min((alive & v).bit_count() for v in row) for row in exclusive[i])
        return losses >= need or all(visit(i + 1, alive & ~v) for v in rows[i])

    return visit(0, (1 << count) - 1)


def exhaustive_seven(rays):
    """Maximize survivors directly over all seven-step assignments."""
    # Independent incidence implementation. For each order construct its list
    # of middle labels by cyclic sliding windows, checking angles by gap size.
    n = len(rays)
    orders = []
    for t in permutations(range(1, n)):
        p = (0,) + t
        if p[1] >= p[-1]:
            continue
        differences = [(rays[p[(j + 1) % n]] - rays[p[j]]) % (2 * n) for j in range(n)]
        if abs(sum(x if x < n else x - 2 * n for x in differences)) == 2 * n:
            orders.append(p)
    full = (1 << len(orders)) - 1
    opts = []
    for a, b, c in combinations(range(n), 3):
        if max(rays[b] - rays[a], rays[c] - rays[b], 2 * n + rays[a] - rays[c]) >= n:
            continue
        row = []
        for first, mid, last in ((b, a, c), (a, b, c), (a, c, b)):
            forbidden = {(first, mid, last), (last, mid, first)}
            row.append(
                sum(
                    1 << i
                    for i, p in enumerate(orders)
                    if not any(
                        window in forbidden
                        for window in zip(p, p[1:] + p[:1], p[2:] + p[:2])
                    )
                )
            )
        opts.append(row)
    half = len(opts) // 2
    masks = [
        [reduce(and_, row, full) for row in product(*block)]
        for block in (opts[:half], opts[half:])
    ]
    return max((a & b).bit_count() for a in masks[0] for b in masks[1])


def nine_witness():
    """Count both relaxed witnesses; identify direct four-line multiplicative conflicts."""
    rays = (0, 1, 2, 4, 6, 8, 12, 14, 16)
    orders, bad = candidates(rays)
    # Witnesses found by coordinate search. Verification uses only integers.
    words = ("20101120201120101122200220", "20101120101120201122200220")
    results = []
    for word in words:
        assert len(word) == len(bad)
        excluded = 0
        for row, digit in zip(bad.values(), word):
            excluded |= row[int(digit)]
        survivors = len(orders) - excluded.bit_count()
        assert survivors == 5130
        chosen = {t: t[int(k)] for t, k in zip(bad, word)}
        # D[p] >= D[q] is forced for each ordered pair (p,q) below.
        inequalities = set()
        for t, mid in chosen.items():
            a, c = (i for i in t if i != mid)
            for end in (a, c):
                inequalities.add(((a, c), tuple(sorted((mid, end)))))
        conflicts = 0
        for a, b, c, d in combinations(sorted(range(9), key=lambda i: rays[i] % 9), 4):
            diagonal1, diagonal2 = sorted((a, c)), sorted((b, d))
            for e, f in (((a, b), (c, d)), ((a, d), (b, c))):
                for first, second in ((e, f), (f, e)):
                    if (tuple(sorted(first)), tuple(diagonal1)) in inequalities and (
                        tuple(sorted(second)),
                        tuple(diagonal2),
                    ) in inequalities:
                        conflicts += 1
        results.append((word, survivors, conflicts))
    assert [conflicts for _, _, conflicts in results] == [1, 0]
    return rays, results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full-seven", action="store_true")
    parser.add_argument("--disjoint-eight", action="store_true")
    args = parser.parse_args()
    for n, target, expected in ((7, 106, 1), (8, 700, 2)):
        systems = list(angular_systems(n))
        assert len(systems) == expected
        audit_orbits(n, systems)
        for rays in systems:
            orders, bad = candidates(rays)
            audit_incidence(rays, orders, bad)
            assert (len(orders), len(bad)) == {7: (183, 14), 8: (1272, 20)}[n]
            ok, nodes = certify(len(orders), bad, target)
            assert ok
            print(n, rays, len(orders), len(bad), "bound", target, "nodes", nodes)
            if args.disjoint_eight and n == 8:
                assert certify_disjoint(len(orders), bad, target)
                print("eight-step bound verified with disjoint losses")
            if args.full_seven and n == 7:
                assert exhaustive_seven(rays) == target
                print(
                    "seven-step maximum verified by exhaustive assignment enumeration"
                )
    print("nine-step relaxation witness", nine_witness())
