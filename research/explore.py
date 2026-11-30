"""Exact, labeled-vector experiments. Run with Python 3; no dependencies."""

import json
import math
from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from pathlib import Path

if not __debug__:
    raise RuntimeError("Verification requires enabled assertions. Run without -O.")


def cross(a, b):
    return a[0] * b[1] - a[1] * b[0]


def sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def on_segment(a, b, p):
    return cross(sub(b, a), sub(p, a)) == 0 and all(
        min(a[i], b[i]) <= p[i] <= max(a[i], b[i]) for i in range(2)
    )


def intersects(a, b, c, d):
    """Test closed-segment intersection, including touching and collinear overlap."""
    u, v = cross(sub(b, a), sub(c, a)), cross(sub(b, a), sub(d, a))
    w, z = cross(sub(d, c), sub(a, c)), cross(sub(d, c), sub(b, c))
    return (u * v < 0 and w * z < 0) or any(
        (
            u == 0 and on_segment(a, b, c),
            v == 0 and on_segment(a, b, d),
            w == 0 and on_segment(c, d, a),
            z == 0 and on_segment(c, d, b),
        )
    )


def simple(steps):
    """Test injectivity on the half-open polygon, allowing parallel forward subdivisions."""
    if len(steps) < 3 or any(s == (0, 0) for s in steps):
        return False
    vertices = [(0, 0)]
    for x, y in steps:
        a, b = vertices[-1]
        vertices.append((a + x, b + y))
    assert vertices[-1] == (0, 0)
    n = len(steps)
    for i, a in enumerate(steps):
        b = steps[(i + 1) % n]
        if cross(a, b) == 0 and a[0] * b[0] + a[1] * b[1] < 0:
            return False
        for j in range(i + 2, n):
            if i == 0 and j == n - 1:
                continue
            if intersects(vertices[i], vertices[i + 1], vertices[j], vertices[j + 1]):
                return False
    return True


def canonical_cycle(order):
    j = order.index(min(order))
    return tuple(order[j:] + order[:j])


def depth(steps):
    """Compute the minimum positive open-side count for an admissible nonempty list."""
    # An attained positive minimum occurs at a boundary direction. Include
    # both sides; for collinear lists a perpendicular direction gives 0,
    # whereas a functional along their common line still gives a witness.
    counts = []
    for v in steps:
        for sign in (-1, 1):
            counts.append(sum(sign * cross(v, w) > 0 for w in steps))
    if max(counts) == 0:
        v = steps[0]
        return min(
            sum(sign * (v[0] * w[0] + v[1] * w[1]) > 0 for w in steps)
            for sign in (-1, 1)
        )
    return min(c for c in counts if c > 0)


def analyze(steps, down=None):
    """Count simple oriented orders, successful contractions and optional direction fibers."""
    n = len(steps)
    fibers = Counter()
    successful = 0
    contraction_hist = Counter()
    for tail in permutations(range(1, n)):
        order = (0,) + tail
        seq = [steps[i] for i in order]
        if not simple(seq):
            continue
        successful += 1
        if down is not None:
            fibers[canonical_cycle([i for i in order if i in down])] += 1
        removable = 0
        for j in range(n):
            rotated = seq[j:] + seq[:j]
            merged = tuple(rotated[0][k] + rotated[1][k] for k in range(2))
            removable += simple([merged] + rotated[2:])
        contraction_hist[removable] += 1
    return {
        "steps": steps,
        "depth": depth(steps),
        "oriented_simple": successful,
        "total": math.factorial(n - 1),
        "probability": str(Fraction(successful, math.factorial(n - 1))),
        "fibers": {str(k): v for k, v in sorted(fibers.items())},
        "contractions": dict(sorted(contraction_hist.items())),
    }


def argmax_experiment():
    """Exhaust all ternary words of lengths 2 through 8, keeping the first maximizer."""
    checked = 0
    sharp = {}
    for m in range(2, 9):
        for z in product((-1, 0, 1), repeat=m):
            for k in range(1, m):
                working = []
                for r in range(m):
                    a = z[r:] + z[:r]
                    sums = [0]
                    for v in a:
                        sums.append(sums[-1] + v)
                    if all(sums[j] < sums[k] for j in range(m + 1) if j != k):
                        working.append(r)
                bound = m // (min(k, m - k) + 1)
                assert len(working) <= bound, (z, k, working, bound)
                checked += 1
                key = f"{m},{k}"
                if len(working) > sharp.get(key, {}).get("count", -1):
                    sharp[key] = {
                        "count": len(working),
                        "z": z,
                        "shifts": working,
                        "bound": bound,
                    }
    return {"checked": checked, "maxima": sharp}


def validate():
    """Check degeneracies and the known labeled extremizers against exact counts."""
    assert simple([(1, 0), (0, 1), (-1, -1)])
    assert simple([(1, 0), (1, 0), (0, 1), (-2, -1)])
    assert not simple([(1, 0), (-1, 0), (0, 1), (0, -1)])
    assert not simple([(2, 2), (-2, 0), (2, -2), (-2, 0)])
    # A repeated nonadjacent vertex and a vertex touching another edge.
    assert not simple([(2, 0), (0, 2), (-2, -2), (-1, 1), (1, -1)])
    assert not simple([(4, 0), (-2, 2), (0, -2), (-2, 1), (0, -1)])
    for n in range(3, 8):
        steps = [(2 - n, 0), (0, 2 - n)] + [(1, 1)] * (n - 2)
        assert analyze(steps)["oriented_simple"] == 2 * math.factorial(n - 2)


if __name__ == "__main__":
    validate()
    result = argmax_experiment()
    baseline = Path(__file__).parent / "fixtures" / "argmax_results.json"
    assert json.loads(json.dumps(result)) == json.loads(baseline.read_text())
    assert result["checked"] == 63972
    print("Validated geometry and known extremizers; argmax cases:", result["checked"])
