#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

static uint64_t rng_state = 16180339887498948ULL;
static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    return rng_state = x;
}
static inline double rand_u01(void) { return (xorshift64() >> 11) * (1.0 / 9007199254740992.0); }
static void normalize(int m, double *arr) {
    double s = 0.0;
    for (int i = 0; i < m; i++) s += arr[i];
    for (int i = 0; i < m; i++) arr[i] /= s;
}

static int g_r, g_k, g_M;
static const double *g_A, *g_B, *g_C;
static int g_fwd_noab, g_full_noab;
static int g_aonly[16];

static void process_pattern(int g_ba) {
    int r = g_r, k = g_k, M = g_M;
    int is_aonly[16] = {0};
    for (int i = 0; i < r - 1; i++) is_aonly[g_aonly[i]] = 1;

    int gb[16], nb = 0, ga[16], na = 0;
    for (int s = 0; s < M; s++) {
        int g = (g_ba + s) % M;
        if (s == 0) { gb[nb++] = g; ga[na++] = g; }
        else if (is_aonly[g]) ga[na++] = g;
        else gb[nb++] = g;
    }

    double c_pref[16]; c_pref[0] = 0.0;
    for (int s = 0; s < M; s++) c_pref[s + 1] = c_pref[s] + g_C[(g_ba + s) % M];

    int pos_gb[16], pos_ga[16];
    for (int j = 0; j < k; j++) pos_gb[j] = (gb[j] - g_ba + M) % M;
    for (int i = 0; i < r; i++) pos_ga[i] = (ga[i] - g_ba + M) % M;

    int valid_rotB[16], n_rotB = 0;
    double b_vmax[16][16], b_vmin[16][16], v_at_ga[16][16];
    for (int rotB = 0; rotB < k; rotB++) {
        int ok = 1; double bsum = 0.0, vj[16]; vj[0] = 0.0;
        for (int j = 1; j < k; j++) {
            double blen = g_B[(j + rotB) % k];
            bsum += blen;
            vj[j] = bsum - c_pref[pos_gb[j]];
            if (vj[j] >= 0.0) { ok = 0; break; }
        }
        if (!ok) continue;
        valid_rotB[n_rotB] = rotB;
        for (int j = 1; j < k; j++) {
            double blen = g_B[(j + rotB) % k];
            b_vmax[n_rotB][j] = vj[j];
            b_vmin[n_rotB][j] = vj[j] - blen;
        }
        for (int i = 1; i < r; i++) {
            double bs = 0.0;
            for (int j = 1; j < k; j++) if (pos_gb[j] < pos_ga[i]) bs += g_B[(j + rotB) % k];
            v_at_ga[n_rotB][i] = bs - c_pref[pos_ga[i]];
        }
        n_rotB++;
    }
    if (n_rotB == 0) return;

    int valid_rotA[16], n_rotA = 0;
    double a_ymax[16][16], a_ymin[16][16], y_at_gb[16][16];
    for (int rotA = 0; rotA < r; rotA++) {
        int ok = 1; double asum = g_A[rotA], yi[16]; yi[0] = 0.0;
        for (int i = 1; i < r; i++) {
            yi[i] = c_pref[pos_ga[i]] - asum;
            if (yi[i] >= 0.0) { ok = 0; break; }
            asum += g_A[(i + rotA) % r];
        }
        if (!ok) continue;
        valid_rotA[n_rotA] = rotA;
        for (int i = 1; i < r; i++) {
            double alen = g_A[(i + rotA) % r];
            a_ymax[n_rotA][i] = yi[i];
            a_ymin[n_rotA][i] = yi[i] - alen;
        }
        for (int j = 1; j < k; j++) {
            double as = g_A[rotA];
            for (int i = 1; i < r; i++) if (pos_ga[i] < pos_gb[j]) as += g_A[(i + rotA) % r];
            y_at_gb[n_rotA][j] = c_pref[pos_gb[j]] - as;
        }
        n_rotA++;
    }
    if (n_rotA == 0) return;

    for (int ib = 0; ib < n_rotB; ib++) {
        for (int ia = 0; ia < n_rotA; ia++) {
            int cross_fwd = 0, cross_bwd = 0;
            for (int j = 1; j < k; j++) {
                double yb = y_at_gb[ia][j];
                double vmin = b_vmin[ib][j], vmax = b_vmax[ib][j];
                for (int i = 1; i < r; i++) {
                    double va = v_at_ga[ib][i];
                    if (vmin <= va && va <= vmax && a_ymin[ia][i] <= yb && yb <= a_ymax[ia][i]) {
                        if (pos_gb[j] > pos_ga[i]) cross_fwd = 1;
                        else cross_bwd = 1;
                    }
                }
            }
            if (!cross_fwd) g_fwd_noab++;
            if (!cross_fwd && !cross_bwd) g_full_noab++;
        }
    }
}

static void rec_aonly(int start, int depth) {
    if (depth == g_r - 1) {
        int is_a[16] = {0};
        for (int i = 0; i < g_r - 1; i++) is_a[g_aonly[i]] = 1;
        for (int g_ba = 0; g_ba < g_M; g_ba++) if (!is_a[g_ba]) process_pattern(g_ba);
        return;
    }
    for (int x = start; x <= g_M - (g_r - 1 - depth); x++) {
        g_aonly[depth] = x;
        rec_aonly(x + 1, depth + 1);
    }
}

static void eval_rk(int r, int k, const double *A, const double *B, const double *C, int *out_fwd, int *out_full) {
    g_r = r; g_k = k; g_M = k + r - 1; g_A = A; g_B = B; g_C = C;
    g_fwd_noab = 0; g_full_noab = 0;
    rec_aonly(0, 0);
    *out_fwd = g_fwd_noab; *out_full = g_full_noab;
}

static int64_t target_rk(int r, int k) {
    int64_t num = 1, den = 1;
    for (int i = 1; i <= k + r - 1; i++) num *= i;
    for (int i = 1; i <= r - 1; i++) den *= i;
    for (int i = 1; i <= k - 1; i++) den *= i;
    return num / den;
}

int main(void) {
    int pairs[][2] = {{3, 3}, {3, 4}, {3, 5}, {3, 6}, {4, 4}};
    for (int p = 0; p < 5; p++) {
        int r = pairs[p][0], k = pairs[p][1], M = k + r - 1;
        int64_t target = target_rk(r, k);
        int max_f = 0, max_full = 0;
        for (int re = 0; re < 40; re++) {
            double A[16], B[16], C[16];
            double sc = (re % 3 == 0) ? 1.0 : ((re % 3 == 1) ? 5.0 : 12.0);
            for (int i = 0; i < r; i++) A[i] = exp(rand_u01() * sc);
            for (int i = 0; i < k; i++) B[i] = exp(rand_u01() * sc);
            for (int i = 0; i < M; i++) C[i] = exp(rand_u01() * sc);
            normalize(r, A); normalize(k, B); normalize(M, C);
            int cf, cfl;
            eval_rk(r, k, A, B, C, &cf, &cfl);
            if (cf > max_f) max_f = cf;
            if (cfl > max_full) max_full = cfl;
            for (int s = 0; s < 150; s++) {
                double nA[16], nB[16], nC[16];
                memcpy(nA, A, 8*r); memcpy(nB, B, 8*k); memcpy(nC, C, 8*M);
                double d = (s < 75) ? 0.5 : 0.1;
                int w = xorshift64() % 3;
                if (w == 0) { int idx = xorshift64() % r; nA[idx] *= exp((rand_u01()*2-1)*d); normalize(r, nA); }
                else if (w == 1) { int idx = xorshift64() % k; nB[idx] *= exp((rand_u01()*2-1)*d); normalize(k, nB); }
                else { int idx = xorshift64() % M; nC[idx] *= exp((rand_u01()*2-1)*d); normalize(M, nC); }
                int nf, nfl;
                eval_rk(r, k, nA, nB, nC, &nf, &nfl);
                if (nf > max_f) max_f = nf;
                if (nfl > max_full) max_full = nfl;
                if (nf >= cf || rand_u01() < exp((nf - cf) / 1.5)) {
                    cf = nf; cfl = nfl;
                    memcpy(A, nA, 8*r); memcpy(B, nB, 8*k); memcpy(C, nC, 8*M);
                }
            }
        }
        printf("(r=%d, k=%d) target=%lld: SA max fwd_only=%d %s, max full=%d %s\n",
               r, k, (long long)target, max_f, max_f > target ? "VIOL!" : "OK",
               max_full, max_full > target ? "VIOL!" : "OK");
    }
    return 0;
}
