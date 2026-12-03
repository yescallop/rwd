#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <stdio.h>

typedef __int128 i128;

static inline i128 cross2(i128 ax, i128 ay, i128 bx, i128 by) {
    return ax * by - ay * bx;
}

static inline i128 dot2(i128 ax, i128 ay, i128 bx, i128 by) {
    return ax * bx + ay * by;
}

static inline int sgn128(i128 v) {
    return (v > 0) - (v < 0);
}

static inline int on_segment(i128 ax, i128 ay, i128 bx, i128 by, i128 px, i128 py) {
    i128 minx = ax < bx ? ax : bx;
    i128 maxx = ax > bx ? ax : bx;
    i128 miny = ay < by ? ay : by;
    i128 maxy = ay > by ? ay : by;
    return (px >= minx && px <= maxx && py >= miny && py <= maxy);
}

/* Exact closed segment intersection check for non-adjacent edges [A,B] and [C,D] */
static inline int seg_intersect(i128 ax, i128 ay, i128 bx, i128 by,
                                i128 cx, i128 cy, i128 dx, i128 dy) {
    /* Fast AABB reject */
    i128 ab_minx = ax < bx ? ax : bx;
    i128 ab_maxx = ax > bx ? ax : bx;
    i128 cd_minx = cx < dx ? cx : dx;
    i128 cd_maxx = cx > dx ? cx : dx;
    if (ab_maxx < cd_minx || cd_maxx < ab_minx) return 0;

    i128 ab_miny = ay < by ? ay : by;
    i128 ab_maxy = ay > by ? ay : by;
    i128 cd_miny = cy < dy ? cy : dy;
    i128 cd_maxy = cy > dy ? cy : dy;
    if (ab_maxy < cd_miny || cd_maxy < ab_miny) return 0;

    i128 d1 = cross2(bx - ax, by - ay, cx - ax, cy - ay);
    i128 d2 = cross2(bx - ax, by - ay, dx - ax, dy - ay);
    i128 d3 = cross2(dx - cx, dy - cy, ax - cx, ay - cy);
    i128 d4 = cross2(dx - cx, dy - cy, bx - cx, by - cy);

    int s1 = sgn128(d1), s2 = sgn128(d2), s3 = sgn128(d3), s4 = sgn128(d4);
    if (((s1 > 0 && s2 < 0) || (s1 < 0 && s2 > 0)) &&
        ((s3 > 0 && s4 < 0) || (s3 < 0 && s4 > 0))) {
        return 1;
    }
    if (s1 == 0 && on_segment(ax, ay, bx, by, cx, cy)) return 1;
    if (s2 == 0 && on_segment(ax, ay, bx, by, dx, dy)) return 1;
    if (s3 == 0 && on_segment(cx, cy, dx, dy, ax, ay)) return 1;
    if (s4 == 0 && on_segment(cx, cy, dx, dy, bx, by)) return 1;
    return 0;
}

/* Check if closed walk given by perm[0..n-1] is simple.
 * Returns 1 if simple, 0 otherwise. */
int is_simple_walk(int n, const int64_t *sx, const int64_t *sy, const int *perm) {
    /* 1. Check adjacent backtracking first (very fast) */
    for (int k = 0; k < n; k++) {
        int i = perm[k];
        int j = perm[(k + 1) == n ? 0 : (k + 1)];
        i128 c = cross2(sx[i], sy[i], sx[j], sy[j]);
        if (c == 0 && dot2(sx[i], sy[i], sx[j], sy[j]) < 0) {
            return 0;
        }
    }
    /* 2. Build waypoints */
    i128 vx[512], vy[512];
    vx[0] = 0; vy[0] = 0;
    for (int k = 0; k < n; k++) {
        int i = perm[k];
        vx[k + 1] = vx[k] + (i128)sx[i];
        vy[k + 1] = vy[k] + (i128)sy[i];
    }
    /* 3. Check non-adjacent edge pairs */
    for (int i = 0; i < n; i++) {
        for (int j = i + 2; j < n; j++) {
            if (i == 0 && j == n - 1) continue; /* cyclically adjacent */
            if (seg_intersect(vx[i], vy[i], vx[i + 1], vy[i + 1],
                              vx[j], vy[j], vx[j + 1], vy[j + 1])) {
                return 0;
            }
        }
    }
    return 1;
}

/* Count number of non-adjacent segment intersections (returns -1 if any adjacent backtrack) */
int count_crossings(int n, const int64_t *sx, const int64_t *sy, const int *perm) {
    for (int k = 0; k < n; k++) {
        int i = perm[k];
        int j = perm[(k + 1) == n ? 0 : (k + 1)];
        i128 c = cross2(sx[i], sy[i], sx[j], sy[j]);
        if (c == 0 && dot2(sx[i], sy[i], sx[j], sy[j]) < 0) {
            return -1;
        }
    }
    i128 vx[512], vy[512];
    vx[0] = 0; vy[0] = 0;
    for (int k = 0; k < n; k++) {
        int i = perm[k];
        vx[k + 1] = vx[k] + (i128)sx[i];
        vy[k + 1] = vy[k] + (i128)sy[i];
    }
    int cnt = 0;
    for (int i = 0; i < n; i++) {
        for (int j = i + 2; j < n; j++) {
            if (i == 0 && j == n - 1) continue;
            if (seg_intersect(vx[i], vy[i], vx[i + 1], vy[i + 1],
                              vx[j], vy[j], vx[j + 1], vy[j + 1])) {
                cnt++;
            }
        }
    }
    return cnt;
}

/* Next lexicographical permutation of arr[start..n-1] */
static inline int next_perm(int *arr, int start, int n) {
    int i = n - 2;
    while (i >= start && arr[i] >= arr[i + 1]) i--;
    if (i < start) return 0;
    int j = n - 1;
    while (arr[j] <= arr[i]) j--;
    int t = arr[i]; arr[i] = arr[j]; arr[j] = t;
    int l = i + 1, r = n - 1;
    while (l < r) {
        t = arr[l]; arr[l] = arr[r]; arr[r] = t;
        l++; r--;
    }
    return 1;
}

/* Exact count of simple oriented cyclic orders (fixing perm[0] = 0). */
int64_t exact_simple_count(int n, const int64_t *sx, const int64_t *sy) {
    int perm[16];
    for (int i = 0; i < n; i++) perm[i] = i;
    int64_t count = 0;
    do {
        if (is_simple_walk(n, sx, sy, perm)) count++;
    } while (next_perm(perm, 1, n));
    return count;
}

/* Exact crossing histogram up to max_k (crossing_hist[0..max_k], overflow in max_k+1, backtrack in max_k+2) */
void exact_crossing_hist(int n, const int64_t *sx, const int64_t *sy, int max_k, int64_t *hist) {
    memset(hist, 0, sizeof(int64_t) * (max_k + 3));
    int perm[16];
    for (int i = 0; i < n; i++) perm[i] = i;
    do {
        int c = count_crossings(n, sx, sy, perm);
        if (c < 0) hist[max_k + 2]++;
        else if (c <= max_k) hist[c]++;
        else hist[max_k + 1]++;
    } while (next_perm(perm, 1, n));
}

/* Classify edge u with predecessor z and successor v:
 * 0 = converging same-side (-z in cone^o(u, v))
 * 1 = diverging same-side (v in cone^o(-u, -z))
 * 2 = inflection (opposite sides: det(u, z)*det(u, v) > 0)
 * 3 = degenerate / collinear flank
 */
static inline int classify_flank(i128 ux, i128 uy, i128 zx, i128 zy, i128 vx, i128 vy) {
    i128 d_uv = cross2(ux, uy, vx, vy);
    i128 d_u_negz = cross2(ux, uy, -zx, -zy);
    int s_uv = sgn128(d_uv);
    int s_unz = sgn128(d_u_negz);
    if (s_uv == 0 || s_unz == 0) return 3;
    if (s_uv == s_unz) {
        /* Same side! Check det(v, -z) vs det(u, v):
         * -z = a*u + b*v => det(v, -z) = a*det(v, u) = -a*det(u, v).
         * So a > 0 (converging) iff sgn(det(v, -z)) == -sgn(det(u, v)). */
        i128 d_v_negz = cross2(vx, vy, -zx, -zy);
        int s_vnz = sgn128(d_v_negz);
        if (s_vnz == -s_uv) return 0; /* converging */
        if (s_vnz == s_uv) return 1;  /* diverging */
        return 3;
    } else {
        return 2; /* inflection */
    }
}

/* Check if edge k in simple walk is strictly supporting (all other vertices strictly on one side of line through v_k, v_{k+1}) */
static inline int is_supporting_edge(int n, const i128 *vx, const i128 *vy, int k) {
    i128 ax = vx[k], ay = vy[k];
    i128 ux = vx[k + 1] - ax, uy = vy[k + 1] - ay;
    int sign = 0;
    int k1 = (k + 1) % n;
    for (int m = 0; m < n; m++) {
        if (m == k || m == k1) continue;
        i128 d = cross2(ux, uy, vx[m] - ax, vy[m] - ay);
        int s = sgn128(d);
        if (s == 0) return 0;
        if (sign == 0) sign = s;
        else if (s != sign) return 0;
    }
    return 1;
}

/* Detailed per-step fiber analysis for a fixed step u_idx (0 <= u_idx < n).
 * Loops over all (n-2)! cyclic orders tau of s \ {u_idx}, and for each tau
 * tries all (n-1) insertion slots for u_idx.
 * Outputs:
 *   out[0] = total simple walks
 *   out[1] = total conv simple walks (for u_idx)
 *   out[2] = total div simple walks
 *   out[3] = total infl simple walks
 *   out[4] = total supp simple walks
 *   out[5] = max over tau of S_total(tau)
 *   out[6] = max over tau of S_conv(tau)
 *   out[7] = max over tau of S_div(tau)
 *   out[8] = max over tau of (S_conv(tau) + S_div(tau))
 *   out[9] = max over tau of S_infl(tau)
 *   out[10] = count of tau with S_total(tau) >= 1
 *   out[11] = count of tau with S_conv(tau) >= 1
 */
void fiber_stats_for_step(int n, const int64_t *sx, const int64_t *sy, int u_idx, int64_t *out) {
    memset(out, 0, sizeof(int64_t) * 12);
    int others[16];
    int m = 0;
    for (int i = 0; i < n; i++) {
        if (i != u_idx) others[m++] = i;
    }
    int perm[16];
    do {
        int s_tot = 0, s_conv = 0, s_div = 0, s_infl = 0, s_supp = 0;
        for (int pos = 0; pos < m; pos++) {
            /* Insert u_idx right after others[pos] */
            int idx = 0;
            for (int k = 0; k < m; k++) {
                perm[idx++] = others[k];
                if (k == pos) perm[idx++] = u_idx;
            }
            if (is_simple_walk(n, sx, sy, perm)) {
                s_tot++;
                int z = others[pos];
                int v = others[(pos + 1) % m];
                int ft = classify_flank(sx[u_idx], sy[u_idx], sx[z], sy[z], sx[v], sy[v]);
                if (ft == 0) s_conv++;
                else if (ft == 1) s_div++;
                else if (ft == 2) s_infl++;
                /* check supporting */
                i128 vx[17], vy[17];
                vx[0] = 0; vy[0] = 0;
                for (int k = 0; k < n; k++) {
                    vx[k + 1] = vx[k] + sx[perm[k]];
                    vy[k + 1] = vy[k] + sy[perm[k]];
                }
                if (is_supporting_edge(n, vx, vy, pos + 1)) s_supp++;
            }
        }
        out[0] += s_tot;
        out[1] += s_conv;
        out[2] += s_div;
        out[3] += s_infl;
        out[4] += s_supp;
        if (s_tot > out[5]) out[5] = s_tot;
        if (s_conv > out[6]) out[6] = s_conv;
        if (s_div > out[7]) out[7] = s_div;
        if (s_conv + s_div > out[8]) out[8] = s_conv + s_div;
        if (s_infl > out[9]) out[9] = s_infl;
        if (s_tot > 0) out[10]++;
        if (s_conv > 0) out[11]++;
    } while (next_perm(others, 1, m));
}

/* Fast xorshift64* PRNG for Monte Carlo */
static inline uint64_t xorshift64(uint64_t *state) {
    uint64_t x = *state;
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    *state = x;
    return x * 2685821657736338717ULL;
}

/* Monte Carlo count of simple walks out of n_samples random cyclic orders */
int64_t mc_simple_count(int n, const int64_t *sx, const int64_t *sy, int64_t n_samples, uint64_t seed) {
    int perm[512];
    for (int i = 0; i < n; i++) perm[i] = i;
    uint64_t st = seed ? seed : 88172645463325252ULL;
    int64_t count = 0;
    for (int64_t s = 0; s < n_samples; s++) {
        /* Fisher-Yates on perm[1..n-1] */
        for (int i = n - 1; i >= 2; i--) {
            int j = 1 + (int)(xorshift64(&st) % (uint64_t)i);
            int t = perm[i]; perm[i] = perm[j]; perm[j] = t;
        }
        if (is_simple_walk(n, sx, sy, perm)) count++;
    }
    return count;
}

/* Exact closed Tukey depth: min over nonzero l of #{i : l(s_i) > 0}
 * Checked over all ray normals ±perp(s_k) and slight tilts (all open half-planes
 * bounded by lines through origin and s_k). */
int closed_tukey_depth(int n, const int64_t *sx, const int64_t *sy) {
    int best = n;
    for (int k = 0; k < n; k++) {
        /* Normal l(v) = cross(s_k, v): positive, negative, zero counts */
        int pos = 0, neg = 0;
        int pos_same = 0, pos_opp = 0;
        for (int i = 0; i < n; i++) {
            i128 c = cross2(sx[k], sy[k], sx[i], sy[i]);
            if (c > 0) pos++;
            else if (c < 0) neg++;
            else {
                i128 d = dot2(sx[k], sy[k], sx[i], sy[i]);
                if (d > 0) pos_same++;
                else pos_opp++;
            }
        }
        /* Closed depth in Lean: exists nonzero l with #{i : l(s_i) > 0} <= d.
         * Using l = ±cross(s_k, .), zero-valued vectors have l = 0 (NOT > 0).
         * So #{l > 0} is simply pos (or neg)!
         *Wait: could a tilted functional give fewer? No, tilting moves pos_same to one side
         * and pos_opp to the other, which only INCREASES #{l > 0} unless we start from an
         * open half-plane. Thus min over all nonzero l of #{l(s_i) > 0} is attained on a ray normal! */
        if (pos < best) best = pos;
        if (neg < best) best = neg;
    }
    return best;
}

/* Fast single-pass computation over all (n-1)! cyclic orders:
 * Computes:
 *   out[0] = total simple walks N0
 *   out[1] = sum over simple walks of |C(P)| (number of converging same-side edges)
 *   out[2] = min over simple walks of |C(P)| (or -1 if N0==0)
 *   out[3] = sum over simple walks of |E_supp(P)| (number of strictly supporting edges)
 *   out[4] = number of simple walks with |C(P)| == 0
 *   per_step_conv[0..n-1] = for each step i, number of simple walks where step i is in C(P)
 */
void exact_uniquecut_stats(int n, const int64_t *sx, const int64_t *sy, int64_t *out, int64_t *per_step_conv) {
    memset(out, 0, sizeof(int64_t) * 5);
    out[2] = n + 1;
    memset(per_step_conv, 0, sizeof(int64_t) * n);
    int perm[16];
    for (int i = 0; i < n; i++) perm[i] = i;
    do {
        if (!is_simple_walk(n, sx, sy, perm)) continue;
        out[0]++;
        int c_cnt = 0;
        for (int k = 0; k < n; k++) {
            int z = perm[(k + n - 1) % n];
            int u = perm[k];
            int v = perm[(k + 1) % n];
            if (classify_flank(sx[u], sy[u], sx[z], sy[z], sx[v], sy[v]) == 0) {
                c_cnt++;
                per_step_conv[u]++;
            }
        }
        out[1] += c_cnt;
        if (c_cnt < out[2]) out[2] = c_cnt;
        if (c_cnt == 0) out[4]++;
        /* supporting edges */
        i128 vx[17], vy[17];
        vx[0] = 0; vy[0] = 0;
        for (int k = 0; k < n; k++) {
            vx[k + 1] = vx[k] + sx[perm[k]];
            vy[k + 1] = vy[k] + sy[perm[k]];
        }
        int s_cnt = 0;
        for (int k = 0; k < n; k++) {
            if (is_supporting_edge(n, vx, vy, k)) s_cnt++;
        }
        out[3] += s_cnt;
    } while (next_perm(perm, 1, n));
    if (out[0] == 0) out[2] = -1;
}

/* For a given mask of marked steps (bitmask mark_mask), compute in one pass over (n-1)! cyclic orders:
 *   out[0] = total simple walks N0
 *   out[1] = simple walks where AT LEAST ONE marked step is strictly supporting (E1)
 *   out[2] = sum over m in M of #{simple walks where m is strictly supporting} (union bound sum)
 *   out[3] = simple walks where AT LEAST ONE marked step is in C(P) (converging same-side)
 *   out[4] = sum over m in M of #{simple walks where m is in C(P)}
 */
void exact_mark_stats(int n, const int64_t *sx, const int64_t *sy, int mark_mask, int64_t *out) {
    memset(out, 0, sizeof(int64_t) * 5);
    int perm[16];
    for (int i = 0; i < n; i++) perm[i] = i;
    do {
        if (!is_simple_walk(n, sx, sy, perm)) continue;
        out[0]++;
        i128 vx[17], vy[17];
        vx[0] = 0; vy[0] = 0;
        for (int k = 0; k < n; k++) {
            vx[k + 1] = vx[k] + sx[perm[k]];
            vy[k + 1] = vy[k] + sy[perm[k]];
        }
        int any_supp = 0, any_conv = 0;
        for (int k = 0; k < n; k++) {
            int u = perm[k];
            if (!((mark_mask >> u) & 1)) continue;
            if (is_supporting_edge(n, vx, vy, k)) {
                any_supp = 1;
                out[2]++;
            }
            int z = perm[(k + n - 1) % n];
            int v = perm[(k + 1) % n];
            if (classify_flank(sx[u], sy[u], sx[z], sy[z], sx[v], sy[v]) == 0) {
                any_conv = 1;
                out[4]++;
            }
        }
        if (any_supp) out[1]++;
        if (any_conv) out[3]++;
    } while (next_perm(perm, 1, n));
}

/* Compute exact count of simple walks in which steps i and j are adjacent (in either order (i,j) or (j,i)). */
int64_t exact_adj_simple_count(int n, const int64_t *sx, const int64_t *sy, int step_i, int step_j) {
    int perm[16];
    for (int i = 0; i < n; i++) perm[i] = i;
    int64_t count = 0;
    do {
        /* Check if step_i and step_j are cyclically adjacent in perm */
        int pi = -1, pj = -1;
        for (int k = 0; k < n; k++) {
            if (perm[k] == step_i) pi = k;
            if (perm[k] == step_j) pj = k;
        }
        int diff = pi - pj;
        if (diff < 0) diff = -diff;
        if (diff != 1 && diff != n - 1) continue;
        if (is_simple_walk(n, sx, sy, perm)) count++;
    } while (next_perm(perm, 1, n));
    return count;
}
