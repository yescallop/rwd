"""Exhaust all oriented cycles on the saved seven-step integer fixture."""

import json
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from math import factorial
from pathlib import Path

from explore import analyze, cross, simple, sub


def check(steps):
    """Verify the supporting-chord lemma and its per-length count on one generic list."""
    n = len(steps)
    u = sum(x > 0 for x, _ in steps)
    orders = factorial(n - 1)
    by_length = Counter()
    successes = 0
    for tail in permutations(range(1, n)):
        seq = [steps[i] for i in (0,) + tail]
        vertices = [(0, 0)]
        for x, y in seq[:-1]:
            a, b = vertices[-1]
            vertices.append((a + x, b + y))
        assert len({p[0] for p in vertices}) == n
        assert all(cross(sub(b, a), sub(c, a)) for a, b, c in combinations(vertices, 3))
        has_chord = False
        for i, a in enumerate(vertices):
            if seq[i][0] <= 0:
                continue
            for k in range(1, n):
                j = (i + k) % n
                b = vertices[j]
                if seq[j - 1][0] <= 0 or a[0] >= b[0]:
                    continue
                heights = [
                    cross(sub(b, a), sub(c, a))
                    for h, c in enumerate(vertices)
                    if h != i and h != j
                ]
                if min(heights) > 0 or max(heights) < 0:
                    has_chord = True
                    by_length[k] += 1
        if simple(seq):
            assert has_chord
            successes += 1
    for k in range(1, n):
        bound = (
            Fraction(2 * u, n - 1)
            if k == 1
            else Fraction(2 * u * (u - 1), (n - 1) * (n - k))
        )
        assert Fraction(by_length[k], orders) <= bound
    return successes, [by_length[k] for k in range(1, n)]


if __name__ == "__main__":
    fixture = json.loads(
        (Path(__file__).parent / "fixtures" / "fiber_results.json").read_text()
    )
    steps = list(map(tuple, fixture["steps"]))
    down = {i for i, (x, y) in enumerate(steps) if x < 0}
    assert json.loads(json.dumps(analyze(steps, down))) == fixture
    observed = check(steps)
    assert observed == (184, [720, 144, 108, 76, 80, 94])
    print("simple cycles and eligible chords by length", observed)
