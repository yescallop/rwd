"""Self-contained Python bindings for librwd_ext.so."""
import ctypes
from fractions import Fraction
from functools import cmp_to_key
import math
from operator import index
import os

_LIB_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), "librwd_ext.so")
_lib = ctypes.CDLL(_LIB_PATH)
_i64_p = ctypes.POINTER(ctypes.c_int64)

_lib.closed_tukey_depth.argtypes = [ctypes.c_int, _i64_p, _i64_p]
_lib.closed_tukey_depth.restype = ctypes.c_int

_lib.exact_simple_count.argtypes = [ctypes.c_int, _i64_p, _i64_p]
_lib.exact_simple_count.restype = ctypes.c_int64

_lib.mc_simple_count.argtypes = [ctypes.c_int, _i64_p, _i64_p, ctypes.c_int64, ctypes.c_uint64]
_lib.mc_simple_count.restype = ctypes.c_int64

_lib.exact_pair_chord_stats.argtypes = [
    ctypes.c_int, _i64_p, _i64_p, _i64_p, _i64_p, _i64_p, _i64_p, _i64_p
]
_lib.exact_pair_chord_stats.restype = None

_lib.mc_pair_chord_stats.argtypes = [
    ctypes.c_int, _i64_p, _i64_p, ctypes.c_int64, ctypes.c_uint64,
    _i64_p, _i64_p, _i64_p, _i64_p, _i64_p
]
_lib.mc_pair_chord_stats.restype = None


def _to_arrays(steps):
    coords = [(index(x), index(y)) for x, y in steps]
    n = len(coords)
    if not 3 <= n <= 511:
        raise ValueError("Expected 3 to 511 nonzero steps")
    if (0, 0) in coords or any(sum(axis) != 0 for axis in zip(*coords)):
        raise ValueError("Expected nonzero steps summing to zero")
    if any(sum(map(abs, axis)) >= 2**61 for axis in zip(*coords)):
        raise ValueError("Coordinates exceed safe range")
    sx = (ctypes.c_int64 * n)(*(x for x, _ in coords))
    sy = (ctypes.c_int64 * n)(*(y for _, y in coords))
    return n, sx, sy


def closed_depth(steps):
    n, sx, sy = _to_arrays(steps)
    return int(_lib.closed_tukey_depth(n, sx, sy))


def exact_count(steps):
    n, sx, sy = _to_arrays(steps)
    if n > 16:
        raise ValueError("Exact enumeration supports n <= 16")
    return int(_lib.exact_simple_count(n, sx, sy))


def exact_scaled(steps):
    """Exact normalized simplicity T(s) = (n-1)p(s) = C(s)/(n-2)!."""
    n = len(steps)
    return Fraction(exact_count(steps), math.factorial(n - 2))


def mc_prob(steps, n_samples=100000, seed=42):
    n, sx, sy = _to_arrays(steps)
    c = int(_lib.mc_simple_count(n, sx, sy, n_samples, seed))
    p = c / n_samples
    se = math.sqrt(p * (1 - p) / n_samples) if c > 0 else 0.0
    return c, p, se


def exact_chord_stats(steps):
    n, sx, sy = _to_arrays(steps)
    if n > 16:
        raise ValueError("Exact enumeration supports n <= 16")
    summ = (ctypes.c_int64 * 4)()
    adj = (ctypes.c_int64 * (n * n))()
    ear = (ctypes.c_int64 * (n * n))()
    neg = (ctypes.c_int64 * (n * n))()
    col = (ctypes.c_int64 * (n * n))()
    _lib.exact_pair_chord_stats(n, sx, sy, summ, adj, ear, neg, col)
    return {
        "N0": int(summ[0]),
        "total_ears": int(summ[1]),
        "total_negs": int(summ[2]),
        "convex": int(summ[3]),
        "adj": [[int(adj[i * n + j]) for j in range(n)] for i in range(n)],
        "ear": [[int(ear[i * n + j]) for j in range(n)] for i in range(n)],
        "neg": [[int(neg[i * n + j]) for j in range(n)] for i in range(n)],
        "col": [[int(col[i * n + j]) for j in range(n)] for i in range(n)],
    }


def mc_chord_stats(steps, n_samples=200000, seed=42):
    n, sx, sy = _to_arrays(steps)
    summ = (ctypes.c_int64 * 4)()
    adj = (ctypes.c_int64 * (n * n))()
    ear = (ctypes.c_int64 * (n * n))()
    neg = (ctypes.c_int64 * (n * n))()
    col = (ctypes.c_int64 * (n * n))()
    _lib.mc_pair_chord_stats(n, sx, sy, n_samples, seed, summ, adj, ear, neg, col)
    return {
        "N0": int(summ[0]),
        "total_ears": int(summ[1]),
        "total_negs": int(summ[2]),
        "convex": int(summ[3]),
        "adj": [[int(adj[i * n + j]) for j in range(n)] for i in range(n)],
        "ear": [[int(ear[i * n + j]) for j in range(n)] for i in range(n)],
        "neg": [[int(neg[i * n + j]) for j in range(n)] for i in range(n)],
        "col": [[int(col[i * n + j]) for j in range(n)] for i in range(n)],
    }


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


def min_depth_markings(steps):
    n = len(steps)
    best_d = n
    markings = set()
    for k in range(n):
        kx, ky = steps[k]
        pos, neg = [], []
        for i in range(n):
            c = kx * steps[i][1] - ky * steps[i][0]
            if c > 0:
                pos.append(i)
            elif c < 0:
                neg.append(i)
        for side in (pos, neg):
            if len(side) < best_d:
                best_d = len(side)
                markings = {frozenset(side)}
            elif len(side) == best_d:
                markings.add(frozenset(side))
    return best_d, [sorted(m) for m in markings]


def contract_pair(steps, i, j):
    nx = steps[i][0] + steps[j][0]
    ny = steps[i][1] + steps[j][1]
    if nx == 0 and ny == 0:
        return None
    res = [steps[k] for k in range(len(steps)) if k != i and k != j]
    res.append((nx, ny))
    return res


def conical_absorb(steps, k, i, j):
    """Absorb s_k = alpha*s_i + beta*s_j (alpha, beta > 0) into s_i and s_j."""
    ix, iy = steps[i]
    jx, jy = steps[j]
    kx, ky = steps[k]
    det = ix * jy - iy * jx
    if det == 0:
        return None
    num_a = kx * jy - ky * jx
    num_b = ix * ky - iy * kx
    if det < 0:
        det, num_a, num_b = -det, -num_a, -num_b
    if num_a <= 0 or num_b <= 0:
        return None
    new_steps = []
    for m, (x, y) in enumerate(steps):
        if m == k:
            continue
        if m == i:
            new_steps.append(((det + num_a) * x, (det + num_a) * y))
        elif m == j:
            new_steps.append(((det + num_b) * x, (det + num_b) * y))
        else:
            new_steps.append((det * x, det * y))
    g = 0
    for x, y in new_steps:
        g = math.gcd(g, math.gcd(abs(x), abs(y)))
    if g > 1:
        new_steps = [(x // g, y // g) for x, y in new_steps]
    return new_steps
