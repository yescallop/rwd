import ctypes
from functools import cmp_to_key
from operator import index
import math
import os
import random
from fractions import Fraction

_LIB_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), "librwd_core.so")
_lib = ctypes.CDLL(_LIB_PATH)

_i64_p = ctypes.POINTER(ctypes.c_int64)
_i32_p = ctypes.POINTER(ctypes.c_int)

_lib.exact_simple_count.argtypes = [ctypes.c_int, _i64_p, _i64_p]
_lib.exact_simple_count.restype = ctypes.c_int64

_lib.exact_crossing_hist.argtypes = [ctypes.c_int, _i64_p, _i64_p, ctypes.c_int, _i64_p]
_lib.exact_crossing_hist.restype = None

_lib.fiber_stats_for_step.argtypes = [ctypes.c_int, _i64_p, _i64_p, ctypes.c_int, _i64_p]
_lib.fiber_stats_for_step.restype = None

_lib.mc_simple_count.argtypes = [ctypes.c_int, _i64_p, _i64_p, ctypes.c_int64, ctypes.c_uint64]
_lib.mc_simple_count.restype = ctypes.c_int64

_lib.closed_tukey_depth.argtypes = [ctypes.c_int, _i64_p, _i64_p]
_lib.closed_tukey_depth.restype = ctypes.c_int

def _to_arrays(steps):
    coords = [(index(x), index(y)) for x, y in steps]
    n = len(coords)
    if not 3 <= n <= 511:
        raise ValueError("Expected 3 to 511 nonzero steps")
    if (0, 0) in coords or any(sum(axis) != 0 for axis in zip(*coords)):
        raise ValueError("Expected nonzero steps summing to zero")
    if any(sum(map(abs, axis)) >= 2**61 for axis in zip(*coords)):
        raise ValueError("Coordinates exceed the safe range for the C determinant tests")
    sx = (ctypes.c_int64 * n)(*(x for x, _ in coords))
    sy = (ctypes.c_int64 * n)(*(y for _, y in coords))
    return n, sx, sy


def _exact_arrays(steps):
    if len(steps) > 16:
        raise ValueError("Exhaustive C counters support at most 16 steps")
    return _to_arrays(steps)


def exact_count(steps):
    n, sx, sy = _exact_arrays(steps)
    return int(_lib.exact_simple_count(n, sx, sy))

def exact_prob(steps):
    n = len(steps)
    c = exact_count(steps)
    return Fraction(c, math.factorial(n - 1))

def exact_scaled(steps):
    """Returns (n-1)*p(s) as exact Fraction. MainConjecture says <= 2."""
    n = len(steps)
    c = exact_count(steps)
    return Fraction(c, math.factorial(n - 2))

def closed_depth(steps):
    n, sx, sy = _to_arrays(steps)
    return int(_lib.closed_tukey_depth(n, sx, sy))

def crossing_hist(steps, max_k=10):
    n, sx, sy = _exact_arrays(steps)
    hist = (ctypes.c_int64 * (max_k + 3))()
    _lib.exact_crossing_hist(n, sx, sy, max_k, hist)
    return [int(hist[i]) for i in range(max_k + 3)]

def fiber_stats(steps, u_idx):
    n, sx, sy = _exact_arrays(steps)
    out = (ctypes.c_int64 * 12)()
    _lib.fiber_stats_for_step(n, sx, sy, u_idx, out)
    return {
        "total": int(out[0]),
        "conv": int(out[1]),
        "div": int(out[2]),
        "infl": int(out[3]),
        "supp": int(out[4]),
        "max_tot": int(out[5]),
        "max_conv": int(out[6]),
        "max_div": int(out[7]),
        "max_same": int(out[8]),
        "max_infl": int(out[9]),
        "q_tot": int(out[10]),
        "q_conv": int(out[11]),
    }

def mc_prob(steps, n_samples=100000, seed=42):
    n, sx, sy = _to_arrays(steps)
    c = int(_lib.mc_simple_count(n, sx, sy, n_samples, seed))
    p = c / n_samples
    se = math.sqrt(p * (1 - p) / n_samples) if c > 0 else 0.0
    return c, p, se

def contract_pair(steps, i, j):
    """Merge steps[i] and steps[j] into steps[i] + steps[j]. Returns None if sum is (0,0)."""
    nx = steps[i][0] + steps[j][0]
    ny = steps[i][1] + steps[j][1]
    if nx == 0 and ny == 0:
        return None
    res = [steps[k] for k in range(len(steps)) if k != i and k != j]
    res.append((nx, ny))
    return res

def random_step_list(n, scale=100, rng=None):
    if rng is None:
        rng = random
    while True:
        pts = [(rng.randint(-scale, scale), rng.randint(-scale, scale)) for _ in range(n - 1)]
        last = (-sum(p[0] for p in pts), -sum(p[1] for p in pts))
        pts.append(last)
        if all(p[0] != 0 or p[1] != 0 for p in pts):
            return pts

def angle_order(steps):
    def compare(i, j):
        x, y = steps[i]
        u, v = steps[j]
        first_half = y > 0 or (y == 0 and x > 0)
        second_half = v > 0 or (v == 0 and u > 0)
        if first_half != second_half:
            return -1 if first_half else 1
        cross = x * v - y * u
        return (cross < 0) - (cross > 0)

    return sorted(range(len(steps)), key=cmp_to_key(compare))

_lib.exact_uniquecut_stats.argtypes = [ctypes.c_int, _i64_p, _i64_p, _i64_p, _i64_p]
_lib.exact_uniquecut_stats.restype = None

def uniquecut_stats(steps):
    n, sx, sy = _exact_arrays(steps)
    out = (ctypes.c_int64 * 5)()
    per_step = (ctypes.c_int64 * n)()
    _lib.exact_uniquecut_stats(n, sx, sy, out, per_step)
    n0 = int(out[0])
    ps = [int(per_step[i]) for i in range(n)]
    return {
        "N0": n0,
        "sum_C": int(out[1]),
        "min_C": int(out[2]),
        "sum_supp": int(out[3]),
        "zero_C_walks": int(out[4]),
        "per_step_C": ps,
        "avg_C": out[1] / n0 if n0 > 0 else 0.0,
        "avg_C_frac": (out[1] / (n0 * n)) if n0 > 0 else 0.0,
        "max_step_C_prob": (max(ps) / n0) if n0 > 0 else 0.0,
        "avg_supp": out[3] / n0 if n0 > 0 else 0.0,
    }

_lib.exact_mark_stats.argtypes = [ctypes.c_int, _i64_p, _i64_p, ctypes.c_int, _i64_p]
_lib.exact_mark_stats.restype = None

_lib.exact_adj_simple_count.argtypes = [ctypes.c_int, _i64_p, _i64_p, ctypes.c_int, ctypes.c_int]
_lib.exact_adj_simple_count.restype = ctypes.c_int64

def mark_stats(steps, mark_indices):
    n, sx, sy = _exact_arrays(steps)
    mask = 0
    for i in mark_indices:
        mask |= (1 << i)
    out = (ctypes.c_int64 * 5)()
    _lib.exact_mark_stats(n, sx, sy, mask, out)
    denom = math.factorial(n - 2)
    return {
        "N0": int(out[0]),
        "E1_supp": int(out[1]),
        "sum_supp": int(out[2]),
        "E1_conv": int(out[3]),
        "sum_conv": int(out[4]),
        "scaled_N0": Fraction(int(out[0]), denom),
        "scaled_E1_supp": Fraction(int(out[1]), denom),
        "scaled_sum_supp": Fraction(int(out[2]), denom),
        "scaled_E1_conv": Fraction(int(out[3]), denom),
        "scaled_sum_conv": Fraction(int(out[4]), denom),
    }

def adj_simple_prob(steps, i, j):
    """Returns P(P simple | i, j adjacent in P) as exact Fraction."""
    n, sx, sy = _exact_arrays(steps)
    c = int(_lib.exact_adj_simple_count(n, sx, sy, i, j))
    # Number of cyclic orders in which i and j are adjacent is 2 * (n-2)!
    return Fraction(c, 2 * math.factorial(n - 2))
