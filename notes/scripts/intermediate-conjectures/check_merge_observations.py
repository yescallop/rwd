"""Exact checks for the strict-ear obstruction and three-ray run counts."""
import ctypes
from collections import Counter
from fractions import Fraction
from itertools import permutations
from math import lcm

from rwd_lib import _lib, _to_arrays, contract_pair, exact_scaled

_lib.is_simple_walk.argtypes = [
    ctypes.c_int,
    ctypes.POINTER(ctypes.c_int64),
    ctypes.POINTER(ctypes.c_int64),
    ctypes.POINTER(ctypes.c_int),
]
_lib.is_simple_walk.restype = ctypes.c_int


def orientation(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def on_segment(a, b, c):
    return orientation(a, b, c) == 0 and all(
        min(a[k], b[k]) <= c[k] <= max(a[k], b[k]) for k in range(2)
    )


def segments_intersect(a, b, c, d):
    if orientation(a, b, c) * orientation(a, b, d) < 0 and (
        orientation(c, d, a) * orientation(c, d, b) < 0
    ):
        return True
    return any((on_segment(a, b, c), on_segment(a, b, d),
                on_segment(c, d, a), on_segment(c, d, b)))


def strict_ear(vertices, i):
    n = len(vertices)
    a, b, c = vertices[i - 1], vertices[i], vertices[(i + 1) % n]
    if orientation(a, b, c) == 0:
        return False
    # The open diagonal must avoid the boundary.
    for j, v in enumerate(vertices):
        w = vertices[(j + 1) % n]
        shared = {a, c} & {v, w}
        if len(shared) == 2:
            return False
        if shared:
            endpoint = shared.pop()
            other = w if v == endpoint else v
            target = c if a == endpoint else a
            if orientation(endpoint, other, target) == 0 and sum(
                (other[k] - endpoint[k]) * (target[k] - endpoint[k]) for k in range(2)
            ) > 0:
                return False
        elif segments_intersect(a, c, v, w):
            return False
    # Once the diagonal avoids the boundary, its midpoint determines its side.
    x, y = (Fraction(a[k] + c[k], 2) for k in range(2))
    crossings = 0
    for j, v in enumerate(vertices):
        w = vertices[(j + 1) % n]
        if (v[1] > y) != (w[1] > y):
            crossings += v[0] + (y - v[1]) * (w[0] - v[0]) / (w[1] - v[1]) > x
    return crossings % 2 == 1


def check_ear_obstruction():
    rays = ((1, 0), (0, 1), (-1, -1))
    steps = [ray for ray in rays for _ in range(3)]
    n, sx, sy = _to_arrays(steps)
    # Fix label 0, enumerate ray words, and choose a canonical labeling per word.
    tails = set(permutations((0, 0, 1, 1, 1, 2, 2, 2)))
    order = (ctypes.c_int * n)()
    ear_histogram = Counter()
    for tail in tails:
        ray_word = (0, *tail)
        labels = [iter(range(3 * r, 3 * r + 3)) for r in range(3)]
        order[:] = [next(labels[r]) for r in ray_word]
        if not _lib.is_simple_walk(n, sx, sy, order):
            continue
        vertices = [(0, 0)]
        for r in ray_word[:-1]:
            x, y = vertices[-1]
            dx, dy = rays[r]
            vertices.append((x + dx, y + dy))
        ear_histogram[sum(strict_ear(vertices, i) for i in range(n))] += 1

    assert len(tails) == 560
    assert ear_histogram == {3: 6, 4: 18}
    assert exact_scaled(steps) == Fraction(12, 35)
    assert exact_scaled(contract_pair(steps, 0, 1)) == Fraction(3, 5)
    assert exact_scaled(contract_pair(steps, 0, 3)) == Fraction(1, 3)
    # By ray and label symmetry, the ear probability is the same for all
    # 27 cross-ray label pairs. A same-ray pair cannot be a strict ear.
    assert Fraction(3 * 6 + 4 * 18, 24 * 27) == Fraction(5, 36) < Fraction(1, 7)
    print("Balanced three-ray ears: 6 words with 3 ears, 18 with 4; pair frequency 5/36.")


def check_run_counts():
    weights = ([100, 101, 102], [100, 103, 107], [100, 105, 111])
    rays = ((1, 0), (0, 1), (-1, -1))
    common = lcm(*(sum(ray) for ray in weights))
    steps = [
        (x * w * (common // sum(lengths)), y * w * (common // sum(lengths)))
        for (x, y), lengths in zip(rays, weights) for w in lengths
    ]
    n, sx, sy = _to_arrays(steps)
    order = (ctypes.c_int * n)()
    fixed = [Counter(), Counter()]
    pooled = [Counter(), Counter()]
    for tail in permutations((0, 1, 2, 4, 5, 6, 7, 8)):
        cycle = (3, *tail)
        order[:] = cycle
        runs = sum(cycle[i] < 3 <= cycle[i - 1] for i in range(n))
        simple = bool(_lib.is_simple_walk(n, sx, sy, order))
        pooled[0][runs] += simple
        pooled[1][runs] += 1
        if tuple(i for i in cycle if i >= 3) == (3, 4, 5, 8, 7, 6):
            fixed[0][runs] += simple
            fixed[1][runs] += 1

    def probabilities(counts):
        return tuple(Fraction(counts[0][r], counts[1][r]) for r in range(1, 4))

    assert probabilities(fixed) == (Fraction(1, 3), Fraction(4, 15), Fraction(1, 4))
    assert probabilities(pooled) == (Fraction(1, 3), Fraction(89, 675), Fraction(23, 300))
    print("G8 run probabilities: fixed", probabilities(fixed), "pooled", probabilities(pooled))


if __name__ == "__main__":
    check_ear_obstruction()
    check_run_counts()
