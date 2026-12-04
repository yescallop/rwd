#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

static int W720[720][13];
static int A_POS[720][3];
static int B_POS[720][4];

static void init_w720(void) {
    int idx = 0;
    for (int g_ba = 0; g_ba < 6; g_ba++) {
        int rem[5], ri = 0;
        for (int g = 0; g < 6; g++) if (g != g_ba) rem[ri++] = g;
        for (int i = 0; i < 5; i++) {
            for (int j = i + 1; j < 5; j++) {
                int a_gaps[3] = {g_ba, rem[i], rem[j]};
                int b_gaps[4]; b_gaps[0] = g_ba; int bi = 1;
                for (int k = 0; k < 5; k++) if (k != i && k != j) b_gaps[bi++] = rem[k];
                for (int p = 0; p < 2; p++) for (int q = p+1; q < 3; q++)
                    if (a_gaps[p] > a_gaps[q]) { int t = a_gaps[p]; a_gaps[p] = a_gaps[q]; a_gaps[q] = t; }
                for (int p = 0; p < 3; p++) for (int q = p+1; q < 4; q++)
                    if (b_gaps[p] > b_gaps[q]) { int t = b_gaps[p]; b_gaps[p] = b_gaps[q]; b_gaps[q] = t; }
                for (int rb = 0; rb < 4; rb++) {
                    int b_at[6] = {-1,-1,-1,-1,-1,-1};
                    for (int t = 0; t < 4; t++) b_at[b_gaps[(rb+t)%4]] = 3 + t;
                    for (int ra = 0; ra < 3; ra++) {
                        int a_at[6] = {-1,-1,-1,-1,-1,-1};
                        for (int t = 0; t < 3; t++) a_at[a_gaps[(ra+t)%3]] = t;
                        int pos = 0, ap = 0, bp = 0;
                        W720[idx][pos] = a_at[g_ba]; A_POS[idx][ap++] = pos++;
                        for (int d = 1; d < 6; d++) {
                            int k = (g_ba + d) % 6;
                            W720[idx][pos++] = 7 + k;
                            if (b_at[k] >= 0) { W720[idx][pos] = b_at[k]; B_POS[idx][bp++] = pos++; }
                            if (a_at[k] >= 0) { W720[idx][pos] = a_at[k]; A_POS[idx][ap++] = pos++; }
                        }
                        W720[idx][pos++] = 7 + g_ba;
                        W720[idx][pos] = b_at[g_ba]; B_POS[idx][bp++] = pos++;
                        idx++;
                    }
                }
            }
        }
    }
}

static int eval_dbl_noab_720(const int64_t *A, const int64_t *B, const int64_t *C) {
    int64_t sx[13], sy[13];
    for (int i = 0; i < 3; i++) { sx[i] = -A[i]; sy[i] = -A[i]; }
    for (int i = 0; i < 4; i++) { sx[3+i] = B[i]; sy[3+i] = 0; }
    for (int i = 0; i < 6; i++) { sx[7+i] = 0; sy[7+i] = C[i]; }
    int cnt = 0;
    for (int idx = 0; idx < 720; idx++) {
        int64_t px[14], py[14];
        px[0] = 0; py[0] = 0;
        for (int i = 0; i < 13; i++) {
            px[i+1] = px[i] + sx[W720[idx][i]];
            py[i+1] = py[i] + sy[W720[idx][i]];
        }
        int ok = 1;
        for (int i = 2; i <= 12; i++) if (px[i] - py[i] >= 0) { ok = 0; break; }
        if (!ok) continue;
        for (int i = 1; i <= 11; i++) if (py[i] >= 0) { ok = 0; break; }
        if (!ok) continue;
        for (int ai = 1; ai < 3 && ok; ai++) {
            int p = A_POS[idx][ai];
            int64_t va = px[p] - py[p];
            int64_t ya_lo = py[p+1], ya_hi = py[p];
            for (int bi = 0; bi < 3; bi++) {
                int q = B_POS[idx][bi];
                int64_t vb_lo = px[q] - py[q], vb_hi = px[q+1] - py[q+1];
                int64_t yb = py[q];
                if (vb_lo <= va && va <= vb_hi && ya_lo <= yb && yb <= ya_hi) {
                    ok = 0; break;
                }
            }
        }
        if (ok) cnt++;
    }
    return cnt;
}

static uint64_t rng_state = 0xfedcba9876543211ULL;
static uint64_t xorshift64(void) {
    uint64_t x = rng_state; x ^= x << 13; x ^= x >> 7; x ^= x << 17; return rng_state = x;
}
static double rand01(void) { return (xorshift64() >> 11) * (1.0 / (1ULL << 53)); }
static void norm_vec(double *raw, int64_t *v, int k, int64_t S) {
    double sum = 0; for (int i = 0; i < k; i++) sum += raw[i];
    int64_t s = 0; int mi = 0;
    for (int i = 0; i < k; i++) {
        v[i] = (int64_t)llround(raw[i] / sum * (double)S);
        if (v[i] < 1) v[i] = 1;
        s += v[i]; if (v[i] > v[mi]) mi = i;
    }
    v[mi] += S - s;
}

int main(void) {
    init_w720();
    const int64_t S = 1000000000LL;
    int gmax = 0;
    int64_t seedA[3] = {98075613, 882163064, 19761323};
    int64_t seedB[4] = {128435157, 60527286, 31478580, 779558977};
    int64_t seedC[6] = {370652074, 132725296, 104638526, 98340407, 88600757, 205042940};

    /* 2000 restarts x 1000 steps = 2,000,000 evals! */
    for (int r = 0; r < 2000; r++) {
        int64_t A[3], B[4], C[6];
        if (r % 4 == 0) {
            memcpy(A, seedA, sizeof(A)); memcpy(B, seedB, sizeof(B)); memcpy(C, seedC, sizeof(C));
        } else {
            double rA[3], rB[4], rC[6];
            for (int i=0;i<3;i++) rA[i] = (r%2==0) ? pow(10.0, rand01()*4.0) : (0.05+rand01());
            for (int i=0;i<4;i++) rB[i] = (r%3==0) ? pow(10.0, rand01()*4.0) : (0.05+rand01());
            for (int i=0;i<6;i++) rC[i] = (r%2==0) ? pow(10.0, rand01()*4.0) : (0.05+rand01());
            if (r % 5 == 0) { rB[0] = 5.0 + 20.0*rand01(); }
            if (r % 7 == 0) { rA[0] = 5.0 + 20.0*rand01(); }
            norm_vec(rA, A, 3, S); norm_vec(rB, B, 4, S); norm_vec(rC, C, 6, S);
        }
        int cur = eval_dbl_noab_720(A, B, C);
        if (cur > gmax) gmax = cur;
        for (int step = 0; step < 1000; step++) {
            int64_t nA[3], nB[4], nC[6];
            memcpy(nA, A, sizeof(A)); memcpy(nB, B, sizeof(B)); memcpy(nC, C, sizeof(C));
            int which = xorshift64() % 3;
            int64_t *arr = (which == 0) ? nA : (which == 1 ? nB : nC);
            int len = (which == 0) ? 3 : (which == 1 ? 4 : 6);
            int i = xorshift64() % len;
            int j = (i + 1 + (xorshift64() % (len - 1))) % len;
            double frac = (step % 4 == 0) ? (0.0005 + 0.02 * rand01()) : (0.01 + 0.5 * rand01());
            int64_t delta = (int64_t)(arr[i] * frac);
            if (delta < 1) delta = 1;
            if (arr[i] - delta >= 1) {
                arr[i] -= delta; arr[j] += delta;
                int val = eval_dbl_noab_720(nA, nB, nC);
                double temp = 1.2 * (1.0 - (double)step / 1000.0) + 0.05;
                if (val >= cur || rand01() < exp((val - cur) / temp)) {
                    memcpy(A, nA, sizeof(A)); memcpy(B, nB, sizeof(B)); memcpy(C, nC, sizeof(C));
                    cur = val;
                    if (cur > gmax) gmax = cur;
                    if (cur > 60) {
                        printf("dbl+noAB VIOLATION (restart %d, step %d)! val=%d > 60\n", r, step, cur);
                        printf("  A=[%lld,%lld,%lld]\n", (long long)A[0], (long long)A[1], (long long)A[2]);
                        printf("  B=[%lld,%lld,%lld,%lld]\n", (long long)B[0], (long long)B[1], (long long)B[2], (long long)B[3]);
                        printf("  C=[%lld,%lld,%lld,%lld,%lld,%lld]\n", (long long)C[0], (long long)C[1], (long long)C[2], (long long)C[3], (long long)C[4], (long long)C[5]);
                        return 0;
                    }
                }
            }
        }
    }
    printf("2,000,000 SA/HC evals on WORDS_720 dbl+noAB: global_max = %d (target <= 60)\n", gmax);
    return 0;
}
