#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <stdio.h>

/*
 * Exact fast evaluator for the reduced pooled (CC, CC) three-run count
 * on zero-sum three-ray lists with populations (3, k, k+2),
 * conditioned on all k B-labels being isolated.
 *
 * Step types:
 *   0 (A): (-w, -w)
 *   1 (B): (+w,  0)
 *   2 (C): ( 0, +w)
 *
 * All weights must be positive int64_t with sum(A) == sum(B) == sum(C) <= 2e18.
 */

static inline int seg_intersect_3ray(
    int t1, int64_t x1a, int64_t y1a, int64_t x1b, int64_t y1b,
    int t2, int64_t x2a, int64_t y2a, int64_t x2b, int64_t y2b
) {
    /* For type 1 (B): y1a == y1b, x1a < x1b.
     * For type 2 (C): x1a == x1b, y1a < y1b.
     * For type 0 (A): x1b < x1a, y1b < y1a, x1a - y1a == x1b - y1b. */
    if (t1 == 1) {
        if (t2 == 1) {
            return (y1a == y2a) && (x1a <= x2b) && (x2a <= x1b);
        } else if (t2 == 2) {
            return (x1a <= x2a) && (x2a <= x1b) && (y2a <= y1a) && (y1a <= y2b);
        } else { /* t2 == 0 (A): x2b < x2a, y2b < y2a */
            int64_t xint = y1a + (x2a - y2a);
            return (x2b <= xint) && (xint <= x2a) && (x1a <= xint) && (xint <= x1b);
        }
    } else if (t1 == 2) {
        if (t2 == 1) {
            return (x2a <= x1a) && (x1a <= x2b) && (y1a <= y2a) && (y2a <= y1b);
        } else if (t2 == 2) {
            return (x1a == x2a) && (y1a <= y2b) && (y2a <= y1b);
        } else { /* t2 == 0 (A) */
            int64_t yint = x1a - (x2a - y2a);
            return (y2b <= yint) && (yint <= y2a) && (y1a <= yint) && (yint <= y1b);
        }
    } else { /* t1 == 0 (A) */
        if (t2 == 1) {
            int64_t xint = y2a + (x1a - y1a);
            return (x1b <= xint) && (xint <= x1a) && (x2a <= xint) && (xint <= x2b);
        } else if (t2 == 2) {
            int64_t yint = x2a - (x1a - y1a);
            return (y1b <= yint) && (yint <= y1a) && (y2a <= yint) && (yint <= y2b);
        } else { /* t2 == 0 (A) */
            return ((x1a - y1a) == (x2a - y2a)) && (x1b <= x2a) && (x2b <= x1a);
        }
    }
}

int is_simple_3ray(int n, const int *types, const int64_t *lens) {
    int64_t vx[64], vy[64];
    vx[0] = 0;
    vy[0] = 0;
    for (int i = 0; i < n; i++) {
        int t = types[i];
        int64_t w = lens[i];
        if (t == 1) {
            vx[i + 1] = vx[i] + w;
            vy[i + 1] = vy[i];
        } else if (t == 2) {
            vx[i + 1] = vx[i];
            vy[i + 1] = vy[i] + w;
        } else {
            vx[i + 1] = vx[i] - w;
            vy[i + 1] = vy[i] - w;
        }
    }
    for (int i = 0; i < n; i++) {
        int ti = types[i];
        int64_t xia = vx[i], yia = vy[i], xib = vx[i + 1], yib = vy[i + 1];
        for (int j = i + 2; j < n; j++) {
            if (i == 0 && j == n - 1) continue;
            if (seg_intersect_3ray(ti, xia, yia, xib, yib,
                                   types[j], vx[j], vy[j], vx[j + 1], vy[j + 1])) {
                return 0;
            }
        }
    }
    return 1;
}

static const int PERMS3[6][3] = {
    {0, 1, 2}, {0, 2, 1}, {1, 0, 2},
    {1, 2, 0}, {2, 0, 1}, {2, 1, 0}
};

static inline int count_12_placements(
    int m,
    const int *sig_t,
    const int64_t *sig_w,
    const int64_t A[3],
    int g_max,
    int g_min,
    int g1,
    int g2
) {
    int n = m + 3;
    int types[64];
    int64_t lens[64];
    int cnt = 0;
    int exts[2] = {g_max, g_min};
    for (int e = 0; e < 2; e++) {
        int gs[3] = {exts[e], g1, g2};
        /* sort gs[0] < gs[1] < gs[2] */
        if (gs[0] > gs[1]) { int tmp = gs[0]; gs[0] = gs[1]; gs[1] = tmp; }
        if (gs[1] > gs[2]) { int tmp = gs[1]; gs[1] = gs[2]; gs[2] = tmp; }
        if (gs[0] > gs[1]) { int tmp = gs[0]; gs[0] = gs[1]; gs[1] = tmp; }

        /* Pre-fill non-A positions once per orientation */
        int pos = 0;
        int a_pos[3] = {0, 0, 0};
        for (int i = 0; i < m; i++) {
            types[pos] = sig_t[i];
            lens[pos] = sig_w[i];
            pos++;
            if (i == gs[0]) { a_pos[0] = pos; types[pos] = 0; pos++; }
            else if (i == gs[1]) { a_pos[1] = pos; types[pos] = 0; pos++; }
            else if (i == gs[2]) { a_pos[2] = pos; types[pos] = 0; pos++; }
        }

        for (int p = 0; p < 6; p++) {
            lens[a_pos[0]] = A[PERMS3[p][0]];
            lens[a_pos[1]] = A[PERMS3[p][1]];
            lens[a_pos[2]] = A[PERMS3[p][2]];
            cnt += is_simple_3ray(n, types, lens);
        }
    }
    return cnt;
}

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

/*
 * Exact reduced pooled count for populations (3, k, k+2) conditioned on
 * all k B-labels being isolated.
 *
 * Outputs:
 *   *out_total_simple: total simple placements across all conditioned cycles
 *   *out_total_cycles: number of conditioned cycles = (k-1)! * C(k+1, 2) * (k+2)!
 *   *out_ties: number of conditioned cycles where gap heights were NOT all distinct
 *   hist[0..12]: optional histogram of per-cycle counts (may be NULL)
 *   comp_sums[0..k*(k+1)/2 - 1]: optional per-composition sum (may be NULL)
 */
void exact_reduced_pooled(
    int k,
    const int64_t A[3],
    const int64_t *B,
    const int64_t *C,
    int64_t *out_total_simple,
    int64_t *out_total_cycles,
    int64_t *out_ties,
    int64_t *hist,
    int64_t *comp_sums
) {
    int nC = k + 2;
    int m = 2 * k + 2;
    int64_t total_simple = 0;
    int64_t total_cycles = 0;
    int64_t ties = 0;
    if (hist) memset(hist, 0, sizeof(int64_t) * 13);

    /* Enumerate all k*(k+1)/2 compositions of k+2 into k positive parts:
     * Type 1: one part of size 3 (slot s in 0..k-1) -> k compositions
     * Type 2: two parts of size 2 (slots s1 < s2 in 0..k-1) -> k*(k-1)/2 compositions
     */
    int num_comps = k * (k + 1) / 2;
    if (comp_sums) memset(comp_sums, 0, sizeof(int64_t) * num_comps);

    int comp_idx = 0;
    for (int mode = 0; mode < 2; mode++) {
        int s1_max = (mode == 0) ? k : (k - 1);
        for (int s1 = 0; s1 < s1_max; s1++) {
            int s2_start = (mode == 0) ? s1 : (s1 + 1);
            int s2_end   = (mode == 0) ? (s1 + 1) : k;
            for (int s2 = s2_start; s2 < s2_end; s2++) {
                /* Build template for this composition:
                 * sig_t[0..m-1]: 1 for B, 2 for C
                 * b_pos[0..k-1]: positions of B's
                 * c_pos[0..nC-1]: positions of C's
                 * g1, g2: the two interior C->C gaps
                 */
                int sig_t[64];
                int b_pos[32], c_pos[32];
                int g1 = -1, g2 = -1;
                int pos = 0, bi = 0, ci = 0;
                for (int slot = 0; slot < k; slot++) {
                    b_pos[bi++] = pos;
                    sig_t[pos++] = 1;
                    int clen = 1;
                    if (mode == 0 && slot == s1) clen = 3;
                    else if (mode == 1 && (slot == s1 || slot == s2)) clen = 2;
                    for (int r = 0; r < clen; r++) {
                        if (r > 0) {
                            if (g1 < 0) g1 = pos - 1;
                            else g2 = pos - 1;
                        }
                        c_pos[ci++] = pos;
                        sig_t[pos++] = 2;
                    }
                }

                int64_t sig_w[64];
                int permB[32], permC[32];
                for (int i = 0; i < k; i++) permB[i] = i;

                int64_t csum = 0;
                do {
                    for (int i = 0; i < k; i++) sig_w[b_pos[i]] = B[permB[i]];
                    for (int i = 0; i < nC; i++) permC[i] = i;
                    do {
                        for (int i = 0; i < nC; i++) sig_w[c_pos[i]] = C[permC[i]];

                        /* Compute gap heights v[0..m-1] */
                        int64_t v[64];
                        int64_t cur = 0;
                        int g_max = 0, g_min = 0;
                        int64_t vmax = -((int64_t)1 << 62), vmin = ((int64_t)1 << 62);
                        for (int i = 0; i < m; i++) {
                            cur += (sig_t[i] == 1) ? sig_w[i] : -sig_w[i];
                            v[i] = cur;
                            if (cur > vmax) { vmax = cur; g_max = i; }
                            if (cur < vmin) { vmin = cur; g_min = i; }
                        }

                        /* Check pairwise distinctness of v[0..m-1] */
                        int has_tie = 0;
                        for (int i = 0; i < m && !has_tie; i++) {
                            for (int j = i + 1; j < m; j++) {
                                if (v[i] == v[j]) { has_tie = 1; break; }
                            }
                        }
                        if (has_tie) ties++;

                        int c = count_12_placements(m, sig_t, sig_w, A, g_max, g_min, g1, g2);
                        csum += c;
                        total_simple += c;
                        total_cycles++;
                        if (hist && c >= 0 && c <= 12) hist[c]++;
                    } while (next_perm(permC, 0, nC));
                } while (k > 1 && next_perm(permB, 1, k));

                if (comp_sums) comp_sums[comp_idx] = csum;
                comp_idx++;
            }
        }
    }

    *out_total_simple = total_simple;
    *out_total_cycles = total_cycles;
    *out_ties = ties;
}

/*
 * Fast Monte Carlo sampler for larger k (e.g. k=5, 6, 7, 8).
 * Uniformly samples conditioned cycles (random composition, random permB with B[0] fixed, random permC).
 */
static inline uint64_t xorshift64(uint64_t *state) {
    uint64_t x = *state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *state = x;
    return x;
}

void sample_reduced_pooled(
    int k,
    const int64_t A[3],
    const int64_t *B,
    const int64_t *C,
    int64_t n_samples,
    uint64_t seed,
    int64_t *out_total_simple,
    int64_t *out_ties,
    int64_t *hist
) {
    int nC = k + 2;
    int m = 2 * k + 2;
    int num_comps = k * (k + 1) / 2;
    int64_t total_simple = 0;
    int64_t ties = 0;
    if (hist) memset(hist, 0, sizeof(int64_t) * 13);

    int permB[32], permC[32];
    int sig_t[64];
    int64_t sig_w[64];
    int b_pos[32], c_pos[32];
    uint64_t rng = seed ? seed : 88172645463325252ULL;

    for (int64_t s = 0; s < n_samples; s++) {
        /* Pick uniform composition out of k*(k+1)/2 */
        int idx = (int)(xorshift64(&rng) % (uint64_t)num_comps);
        int mode = 0, s1 = 0, s2 = 0;
        if (idx < k) {
            mode = 0;
            s1 = idx;
            s2 = idx;
        } else {
            mode = 1;
            int rem = idx - k;
            /* map rem in 0..k*(k-1)/2 - 1 to 0 <= s1 < s2 < k */
            s1 = 0;
            while (rem >= k - 1 - s1) {
                rem -= (k - 1 - s1);
                s1++;
            }
            s2 = s1 + 1 + rem;
        }

        int g1 = -1, g2 = -1;
        int pos = 0, bi = 0, ci = 0;
        for (int slot = 0; slot < k; slot++) {
            b_pos[bi++] = pos;
            sig_t[pos++] = 1;
            int clen = 1;
            if (mode == 0 && slot == s1) clen = 3;
            else if (mode == 1 && (slot == s1 || slot == s2)) clen = 2;
            for (int r = 0; r < clen; r++) {
                if (r > 0) {
                    if (g1 < 0) g1 = pos - 1;
                    else g2 = pos - 1;
                }
                c_pos[ci++] = pos;
                sig_t[pos++] = 2;
            }
        }

        for (int i = 0; i < k; i++) permB[i] = i;
        for (int i = k - 1; i > 1; i--) {
            int j = 1 + (int)(xorshift64(&rng) % (uint64_t)i);
            int tmp = permB[i]; permB[i] = permB[j]; permB[j] = tmp;
        }
        for (int i = 0; i < nC; i++) permC[i] = i;
        for (int i = nC - 1; i > 0; i--) {
            int j = (int)(xorshift64(&rng) % (uint64_t)(i + 1));
            int tmp = permC[i]; permC[i] = permC[j]; permC[j] = tmp;
        }

        for (int i = 0; i < k; i++) sig_w[b_pos[i]] = B[permB[i]];
        for (int i = 0; i < nC; i++) sig_w[c_pos[i]] = C[permC[i]];

        int64_t v[64];
        int64_t cur = 0;
        int g_max = 0, g_min = 0;
        int64_t vmax = -((int64_t)1 << 62), vmin = ((int64_t)1 << 62);
        for (int i = 0; i < m; i++) {
            cur += (sig_t[i] == 1) ? sig_w[i] : -sig_w[i];
            v[i] = cur;
            if (cur > vmax) { vmax = cur; g_max = i; }
            if (cur < vmin) { vmin = cur; g_min = i; }
        }

        int has_tie = 0;
        for (int i = 0; i < m && !has_tie; i++) {
            for (int j = i + 1; j < m; j++) {
                if (v[i] == v[j]) { has_tie = 1; break; }
            }
        }
        if (has_tie) ties++;

        int c = count_12_placements(m, sig_t, sig_w, A, g_max, g_min, g1, g2);
        total_simple += c;
        if (hist && c >= 0 && c <= 12) hist[c]++;
    }

    *out_total_simple = total_simple;
    *out_ties = ties;
}

/* -------------------------------------------------------------------------
 * Fixed-cyclic-order orbit evaluator O(B, C) of size k * C(k+2, 2).
 * Evaluates actual CCW, actual CW, and the 1D forward-return upper bound
 * N_fwd (as well as diagnostic tightenings F1..F5).
 * ------------------------------------------------------------------------- */
static inline int64_t first_return_fwd_internal(const int *rt, const int64_t *rw, int s, int e) {
    int64_t v = 0, csum = 0;
    for (int i = s; i < e; i++) {
        if (rt[i] == 2) {
            v -= rw[i];
            csum += rw[i];
        } else {
            if (v < 0 && v + rw[i] >= 0) return csum;
            v += rw[i];
        }
    }
    return ((int64_t)1 << 60);
}

static const int EVEN3_ORBIT[3][3] = {{0, 1, 2}, {1, 2, 0}, {2, 0, 1}};

/*
 * out_stats[0] = total actual CCW simple placements
 * out_stats[1] = total actual CW simple placements
 * out_stats[2] = total N_fwd (x > C1, y < C2_fwd, z < C3_fwd)
 * out_stats[3] = total N_fwd_even (3 cyclic perms of A)
 * out_stats[4] = total raw U_CCW (x > C1, z < C3)
 * out_stats[5] = total U_C1_C3f (x > C1, z < C3_fwd)
 * out_stats[6] = max fixed-empty-pair sum (CCW+CW over size-k sub-orbit)
 * out_stats[7] = max fixed-rot sum (CCW+CW over size-C(k+2,2) sub-orbit)
 * out_stats[8] = number of cycles where actual CCW > N_fwd (must always be 0!)
 * out_stats[9] = number of cycles with height ties
 */
void eval_fixed_cyclic_orbit(
    int k,
    const int64_t A[3],
    const int64_t *B,
    const int64_t *C,
    int64_t out_stats[10]
) {
    memset(out_stats, 0, sizeof(int64_t) * 10);
    int nC = k + 2;
    int m = 2 * k + 2;
    int n = m + 3;
    int sig_t[64], rt[64], types[64];
    int64_t sig_w[64], rw[64], v[64], lens[64];
    int64_t rot_sums[32];
    memset(rot_sums, 0, sizeof(rot_sums));

    for (int e1 = 0; e1 < nC; e1++) {
        for (int e2 = e1 + 1; e2 < nC; e2++) {
            int64_t pair_sum = 0;
            for (int rot = 0; rot < k; rot++) {
                int pos = 0, bi = rot, g1 = -1, g2 = -1;
                for (int i = 0; i < nC; i++) {
                    sig_t[pos] = 2; sig_w[pos] = C[i]; pos++;
                    if (i == e1) g1 = pos - 1;
                    else if (i == e2) g2 = pos - 1;
                    else {
                        sig_t[pos] = 1; sig_w[pos] = B[bi % k]; bi++; pos++;
                    }
                }
                int64_t cur = 0, vmax = -((int64_t)1 << 62), vmin = ((int64_t)1 << 62);
                int g_max = 0, g_min = 0;
                for (int i = 0; i < m; i++) {
                    cur += (sig_t[i] == 1) ? sig_w[i] : -sig_w[i];
                    v[i] = cur;
                    if (cur > vmax) { vmax = cur; g_max = i; }
                    if (cur < vmin) { vmin = cur; g_min = i; }
                }
                int ht = 0;
                for (int i = 0; i < m && !ht; i++)
                    for (int j = i + 1; j < m; j++)
                        if (v[i] == v[j]) { ht = 1; break; }
                if (ht) {
                    out_stats[9]++;
                    continue;
                }

                /* Rotate to start right after g_max */
                for (int i = 0; i < m; i++) {
                    int idx = (g_max + 1 + i) % m;
                    rt[i] = sig_t[idx];
                    rw[i] = sig_w[idx];
                }
                int r1 = (g1 - g_max - 1 + m) % m;
                int r2 = (g2 - g_max - 1 + m) % m;
                if (r1 > r2) { int tmp = r1; r1 = r2; r2 = tmp; }

                int64_t C1 = 0, C3 = 0;
                for (int i = 0; i <= r1; i++) if (rt[i] == 2) C1 += rw[i];
                for (int i = r2 + 1; i < m; i++) if (rt[i] == 2) C3 += rw[i];
                int64_t C2f = first_return_fwd_internal(rt, rw, r1 + 1, r2 + 1);
                int64_t C3f = first_return_fwd_internal(rt, rw, r2 + 1, m);

                int nfwd = 0, nfwd_ev = 0, u_raw = 0, u_c1c3f = 0;
                for (int p = 0; p < 6; p++) {
                    int64_t x = A[PERMS3[p][0]], y = A[PERMS3[p][1]], z = A[PERMS3[p][2]];
                    if (x > C1 && z < C3) u_raw++;
                    if (x > C1 && z < C3f) u_c1c3f++;
                    if (x > C1 && y < C2f && z < C3f) nfwd++;
                }
                for (int p = 0; p < 3; p++) {
                    int64_t x = A[EVEN3_ORBIT[p][0]], y = A[EVEN3_ORBIT[p][1]], z = A[EVEN3_ORBIT[p][2]];
                    if (x > C1 && y < C2f && z < C3f) nfwd_ev++;
                }

                /* Actual CCW and CW counts */
                int exts[2] = {g_max, g_min};
                int ccw = 0, cw = 0;
                for (int e = 0; e < 2; e++) {
                    int gs[3] = {exts[e], g1, g2};
                    if (gs[0] > gs[1]) { int t = gs[0]; gs[0] = gs[1]; gs[1] = t; }
                    if (gs[1] > gs[2]) { int t = gs[1]; gs[1] = gs[2]; gs[2] = t; }
                    if (gs[0] > gs[1]) { int t = gs[0]; gs[0] = gs[1]; gs[1] = t; }
                    int p2 = 0, a_pos[3] = {0, 0, 0};
                    for (int i = 0; i < m; i++) {
                        types[p2] = sig_t[i]; lens[p2] = sig_w[i]; p2++;
                        if (i == gs[0]) { a_pos[0] = p2; types[p2] = 0; p2++; }
                        else if (i == gs[1]) { a_pos[1] = p2; types[p2] = 0; p2++; }
                        else if (i == gs[2]) { a_pos[2] = p2; types[p2] = 0; p2++; }
                    }
                    for (int p = 0; p < 6; p++) {
                        lens[a_pos[0]] = A[PERMS3[p][0]];
                        lens[a_pos[1]] = A[PERMS3[p][1]];
                        lens[a_pos[2]] = A[PERMS3[p][2]];
                        int ok = is_simple_3ray(n, types, lens);
                        if (e == 0) ccw += ok; else cw += ok;
                    }
                }

                if (ccw > nfwd) out_stats[8]++;
                out_stats[0] += ccw;
                out_stats[1] += cw;
                out_stats[2] += nfwd;
                out_stats[3] += nfwd_ev;
                out_stats[4] += u_raw;
                out_stats[5] += u_c1c3f;
                pair_sum += (ccw + cw);
                rot_sums[rot] += (ccw + cw);
            }
            if (pair_sum > out_stats[6]) out_stats[6] = pair_sum;
        }
    }
    for (int r = 0; r < k; r++) {
        if (rot_sums[r] > out_stats[7]) out_stats[7] = rot_sums[r];
    }
}
