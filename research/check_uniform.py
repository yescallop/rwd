"""Exact checks for the universal bound's identities and its two obstructions.

No floating point, Lean or external solver is needed. Run with Python 3.10+.
"""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import (
    combinations,
    combinations_with_replacement,
    pairwise,
    permutations,
)
from math import comb, factorial

from angular_count import candidates
from explore import cross, intersects


def maximum(word):
    """Include both endpoints of the partial-sum walk."""
    height = peak = 0
    for z in word:
        height += z
        peak = max(peak, height)
    return peak


def cycles(permutation):
    """Return the disjoint cycles of a permutation given in image notation."""
    remaining = set(range(len(permutation)))
    result = []
    while remaining:
        i = min(remaining)
        cycle = []
        while i in remaining:
            remaining.remove(i)
            cycle.append(i)
            i = permutation[i]
        result.append(cycle)
    return result


def check_maximum():
    """Compare the entire maximum and cycle-sum distributions, including multiplicities."""
    cases = 0
    for m in range(1, 7):
        orders = list(permutations(range(m)))
        decomposed = [cycles(p) for p in orders]
        for values in combinations_with_replacement(range(-2, 3), m):
            empirical = Counter(maximum(values[i] for i in order) for order in orders)
            spitzer = Counter(
                sum(max(0, sum(values[i] for i in cycle)) for cycle in cs)
                for cs in decomposed
            )
            assert empirical == spitzer
            cases += 1
    assert cases == 461
    return cases


def check_pivot_exposure():
    """Compare the reduced-cycle recurrence with direct enumeration, including empty lists."""

    @cache
    def by_exposure(values, bound):
        m = len(values)
        if m == 0:
            return Fraction(1)
        probability = Fraction(0)
        for l in range(m):
            for companions in combinations(range(1, m), l):
                cycle_sum = values[0] + sum(values[i] for i in companions)
                if abs(cycle_sum) <= bound:
                    outside = tuple(
                        values[i] for i in range(1, m) if i not in companions
                    )
                    probability += by_exposure(outside, bound) / (m * comb(m - 1, l))
        return probability

    for values in [
        (),
        (0,),
        (7,),
        (3, -1, -2),
        (2, 2, -5, 1, 0),
        (4, -4, 3, -3, 1, -1),
    ]:
        orders = list(permutations(range(len(values))))
        for a in (1, 2):
            within = sum(
                all(abs(sum(values[i] for i in c)) <= 3 * a for c in cycles(p))
                for p in orders
            )
            exact = by_exposure(values, 3 * a)
            assert exact == Fraction(within, len(orders))
            if abs(sum(values)) <= 2 * a:
                good = sum(maximum(values[i] for i in p) <= a for p in orders)
                assert Fraction(good, len(orders)) <= exact


def check_seam(values):
    """Recount each oriented incident pair at a strict cyclic maximum after deletion."""
    # For a marked pair (i,j) in this order, the peak would follow i.
    # Compare the marked-seam count directly against the deletion experiment.
    n = len(values)
    assert sum(values) == 0
    observed = Counter()
    for tail in permutations(range(1, n)):
        order = (0,) + tail
        heights = [0]
        for a in order[:-1]:
            heights.append(heights[-1] + values[a])
        if heights.count(max(heights)) == 1:
            r = heights.index(max(heights))
            observed[order[r - 1], order[r]] += 1
    for i, j in permutations(range(n), 2):
        others = [v for k, v in enumerate(values) if k not in (i, j)]
        count = sum(maximum(w) < -values[j] for w in permutations(others))
        assert observed[i, j] == count
    return sum(observed.values())


def check_nine():
    """Verify the strict nonclosed realization and the four sign premises for closure."""
    rays = (0, 1, 2, 4, 6, 8, 12, 14, 16)
    word = "20101120101120201122200220"
    _, rows = candidates(rays)
    expected = {t: t[int(x)] for t, x in zip(rows, word)}
    assert len(expected) == len(word)
    # Explicit realization of ALL strict comparisons before imposing closure.
    scales = (468, 585, 780, 1260, 1260, 720, 1100, 1620, 900)
    horizontal = [s if d < 9 else -s for d, s in zip(rays, scales)]
    xy = [(a, a * (d % 9)) for d, a in zip(rays, horizontal)]
    assert all(
        (cross(xy[i], xy[j]) > 0) == (0 < (rays[j] - rays[i]) % 18 < 9)
        for i, j in permutations(range(9), 2)
    )
    for t, mid in expected.items():
        a, c = [j for j in t if j != mid]
        assert abs(cross(xy[a], xy[c])) > max(
            abs(cross(xy[mid], xy[j])) for j in (a, c)
        )
    total = tuple(map(sum, zip(*xy)))
    assert total == (1453, 2805)

    # Verify the sign and coefficient premises of the symbolic proof.
    for i, large, small, sign in [
        (0, 3, 6, 1),
        (3, 2, 6, -1),
        (7, 0, 5, 1),
        (7, 8, 4, 1),
    ]:
        assert expected[tuple(sorted((i, large, small)))] == small
        assert cross(xy[i], xy[large]) * sign > 0 > cross(xy[i], xy[small]) * sign
    assert all(
        cross(xy[a], xy[b]) > 0 for a, b in [(0, 2), (0, 3), (7, 3), (7, 0), (7, 1)]
    )
    return total


def word_simple(word, directions):
    """Test an open window on the three given nonopposite rays."""
    points = [(0, 0)]
    for letter in word:
        x, y = points[-1]
        dx, dy = directions[letter]
        points.append((x + dx, y + dy))
    for i, j in combinations(range(len(word)), 2):
        if j == i + 1:
            continue  # none of these directions are opposite
        if intersects(points[i], points[i + 1], points[j], points[j + 1]):
            return False
    return True


def window_check(m=11, q=2, b=3):
    """Enumerate the designated sufficient event, including its exact multiplicity."""
    k = 2 * q
    assert q >= 1 and b >= 3 and m >= b * (k - 1) and m > b * q
    n = m + k
    # Cyclic words rooted at a distinguished A. Other rare labels within
    # each type contribute the same multiplicity to every choice below.
    total = hits = 0
    vectors = [(2 * q, 0), (-m, 2 * q), (-m, -2 * q)]
    for gaps_end in combinations(range(m + k - 1), k - 1):
        stops = (-1,) + gaps_end + (m + k - 1,)
        gaps = [v - u - 1 for u, v in pairwise(stops)]
        for other_a in combinations(range(1, k), q - 1):
            total += 1
            rare = [1 if i == 0 or i in other_a else 2 for i in range(k)]
            if gaps.count(0) != 1 or any(0 < x < b for x in gaps):
                continue
            j = gaps.index(0)
            if rare[j] == rare[(j + 1) % k]:
                continue
            hits += 1
            word = [x for r, g in zip(rare, gaps) for x in [r] + [0] * g]
            # The three ray slots 0,1,2 preserve their short-turn signs.
            turn = sum((v - u + 1) % 3 - 1 for u, v in zip(word, word[1:] + word[:1]))
            assert abs(turn) == 3
            assert all(word_simple((word + word)[i : i + b], vectors) for i in range(n))
    predicted = Fraction(k * q, m + k - 1) * Fraction(
        comb(m + k - 2 - b * (k - 1), k - 2), comb(m + k - 2, k - 2)
    )
    assert Fraction(hits, total) == predicted
    return hits, total, predicted


if __name__ == "__main__":
    print("maximum distribution cases", check_maximum())
    check_pivot_exposure()
    print("exact pivot-cycle recurrences and barrier inclusions passed")
    for values in [
        (-3, 1, 1, 1, 0, 0, 0),
        (-4, -2, 1, 2, 3, 0),
        (-2, -1, -1, 1, 1, 2),
        (0, 0, 0, 0),
        (1, -1),
        (2, -1, -1),
    ]:
        count = check_seam(values)
        if values == (-3, 1, 1, 1, 0, 0, 0):
            assert Fraction(count, factorial(6)) == Fraction(3, 6)
    print("seam deletion identities passed")
    print("nonclosed nine-step witness sum", check_nine())
    print("bounded-window count", window_check())
