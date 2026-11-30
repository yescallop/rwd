"""Optional discovery LP for Section 5. Requires SciPy.

The certificate itself is elementary and checked by check_uniform.py.
This run tests feasibility on fixed slopes only.
"""

from random import Random

import numpy as np
from angular_count import candidates
from scipy.optimize import linprog

RAYS = (0, 1, 2, 4, 6, 8, 12, 14, 16)
WORD = "20101120101120201122200220"


def comparisons():
    """Expand every chosen middle into its two determinant inequalities."""
    _, triples = candidates(RAYS)
    result = []
    for triple, k in zip(triples, map(int, WORD)):
        mid = triple[k]
        a, c = [end for end in triple if end != mid]
        # For each (i,b,j), the necessary condition is D[i,j]>=D[i,b].
        result.extend([(a, mid, c), (c, mid, a)])
    return result


def feasible(slopes, constraints, closed, strict_margin=0):
    """Check a fixed-slope LP; strict_margin=1 tests homogeneous strict comparisons."""
    sign = np.array([1 if r < 9 else -1 for r in RAYS])
    t = np.array([slopes[r % 9] for r in RAYS])
    # Magnitudes of the chosen ray representatives are free positive scales.
    # Cancel the common scale of i in each comparison.
    rows = []
    for i, b, j in constraints:
        row = np.zeros(9)
        row[b], row[j] = abs(t[i] - t[b]), -abs(t[i] - t[j])
        rows.append(row)
    result = linprog(
        np.ones(9),
        A_ub=rows,
        b_ub=[-strict_margin] * len(rows),
        A_eq=[sign, sign * t] if closed else None,
        b_eq=[0, 0] if closed else None,
        bounds=(1, None),
        method="highs",
    )
    if result.status not in (0, 2):
        raise RuntimeError(result.message)
    return result.status == 0


if __name__ == "__main__":
    all_comparisons = comparisons()
    four = [(0, 6, 3), (3, 6, 2), (7, 5, 0), (7, 4, 8)]
    assert set(four).issubset(all_comparisons) and len(all_comparisons) == 52
    rng = Random(1)
    samples = [range(9)] + [sorted(rng.sample(range(1000), 9)) for _ in range(20)]
    assert feasible(samples[0], all_comparisons, False, strict_margin=1)
    assert all(not feasible(t, four, True) for t in samples)
    print("Without closure all 52 strict comparisons pass at equally spaced slopes.")
    print("With closure the four weak comparisons fail at all 21 tested slope lists.")
