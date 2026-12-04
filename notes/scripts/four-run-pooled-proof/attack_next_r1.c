#include <stdio.h>
#include <stdlib.h>
#include <inttypes.h>
#include <string.h>
#include <math.h>

static const int PERMS3[6][3] = {{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};

static void eval_next_both(const int64_t *A, const int64_t *B, const int64_t *C, int k, int64_t S, int *all_out, int *even_out) {
    int mC = k + 2;
    int tot_all = 0, tot_even = 0;
    for (int e1 = 0; e1 < mC; e1++) {
        for (int e2 = e1 + 1; e2 < mC; e2++) {
            int b_gaps[8], bi = 0;
            for (int g = 0; g < mC; g++) if (g != e1 && g != e2) b_gaps[bi++] = g;
            for (int rot = 0; rot < k; rot++) {
                int b_at[8];
                for (int g = 0; g < mC; g++) b_at[g] = -1;
                for (int t = 0; t < k; t++) b_at[b_gaps[(rot+t)%k]] = t;

                int64_t v = 0, vmax = -(1LL << 60);
                int g_ba = -1;
                for (int g = 0; g < mC; g++) {
                    v -= C[g];
                    if (b_at[g] >= 0) {
                        v += B[b_at[g]];
                        if (v > vmax) { vmax = v; g_ba = g; }
                    }
                }
                int g1 = -1, g2 = -1;
                for (int d = 1; d < mC; d++) {
                    int g = (g_ba + d) % mC;
                    if (g == e1 || g == e2) { if (g1 < 0) g1 = g; else g2 = g; }
                }
                v = 0;
                int64_t Sc = 0, v_g1 = 0, v_g2 = 0, C1 = 0, C12 = 0;
                int arc = 1;
                int64_t C2_fwd = 2 * S, C3_fwd = 2 * S;
                int64_t first_g1_in_g3 = -1;
                for (int d = 1; d < mC; d++) {
                    int g = (g_ba + d) % mC;
                    v -= C[g]; Sc += C[g];
                    if (g == g1) { v_g1 = v; C1 = Sc; arc = 2; }
                    else if (g == g2) { v_g2 = v; C12 = Sc; arc = 3; }
                    else {
                        int64_t v0 = v; v += B[b_at[g]];
                        if (arc == 2 && v0 <= v_g1 && v_g1 <= v && (Sc - C1) < C2_fwd) C2_fwd = Sc - C1;
                        if (arc == 3 && v0 <= v_g2 && v_g2 <= v && (Sc - C12) < C3_fwd) C3_fwd = Sc - C12;
                        if (arc == 3 && v_g2 < v_g1 && first_g1_in_g3 < 0 && v0 <= v_g1 && v_g1 <= v) {
                            first_g1_in_g3 = Sc;
                        }
                    }
                }
                if ((S - C12) < C3_fwd) C3_fwd = S - C12;
                if (v_g2 < v_g1 && first_g1_in_g3 < 0) first_g1_in_g3 = S;
                int64_t C1_ext = C1 + ((v_g2 < v_g1) ? (S - first_g1_in_g3) : 0);
                for (int p = 0; p < 6; p++) {
                    if (A[PERMS3[p][0]] > C1_ext && A[PERMS3[p][1]] < C2_fwd && A[PERMS3[p][2]] < C3_fwd) {
                        tot_all++;
                        if (p == 0 || p == 3 || p == 4) tot_even++;
                    }
                }
            }
        }
    }
    *all_out = tot_all;
    *even_out = tot_even;
}

static uint64_t rng_state = 0x13579bdf2468ace0ULL;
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
    const int64_t S = 1000000000LL;
    for (int mode = 0; mode < 2; mode++) { /* 0: attack N_ext_all, 1: attack N_ext_even */
        for (int k = 3; k <= 4; k++) {
            int target = (mode == 0) ? ((k == 3) ? 60 : 120) : ((k == 3) ? 30 : 60);
            int gmax = 0, violated = 0, evaluations = 0;
            for (int r = 0; r < 1000 && !violated; r++) {
                double rA[3], rB[8], rC[8];
                int reg = r % 4;
                if (reg == 0) { /* r=1 regime: two medium B's, one large C, tiny remaining B's */
                    for (int i=0;i<3;i++) rA[i] = pow(10.0, rand01()*3.0);
                    rB[0] = 0.45 + 0.35*rand01(); rB[1] = 0.15 + 0.35*rand01();
                    for (int i=2;i<k;i++) rB[i] = pow(10.0, -4.0 + 2.0*rand01());
                    rC[0] = 0.05 + 0.2*rand01(); rC[k+1] = 0.4 + 0.4*rand01();
                    for (int i=1;i<k+1;i++) rC[i] = 0.02 + 0.15*rand01();
                } else if (reg == 1) { /* F5-like: one dominant A, one dominant B, two large C's */
                    rA[0] = 0.95 + 0.049*rand01(); rA[1] = 0.02*rand01()+1e-4; rA[2] = 0.02*rand01()+1e-4;
                    rB[0] = 0.90 + 0.09*rand01();
                    for (int i=1;i<k;i++) rB[i] = pow(10.0, -3.5 + 2.5*rand01());
                    rC[0] = 0.4; rC[1] = 0.4;
                    for (int i=2;i<k+2;i++) rC[i] = pow(10.0, -3.5 + 2.5*rand01());
                } else if (reg == 2) {
                    for (int i=0;i<3;i++) rA[i] = pow(10.0, rand01()*4.0);
                    for (int i=0;i<k;i++) rB[i] = pow(10.0, rand01()*4.0);
                    for (int i=0;i<k+2;i++) rC[i] = pow(10.0, rand01()*4.0);
                } else {
                    for (int i=0;i<3;i++) rA[i] = 0.1+rand01();
                    for (int i=0;i<k;i++) rB[i] = 0.1+rand01();
                    for (int i=0;i<k+2;i++) rC[i] = 0.1+rand01();
                }
                int64_t A[3], B[8], C[8];
                norm_vec(rA, A, 3, S); norm_vec(rB, B, k, S); norm_vec(rC, C, k+2, S);
                int va, ve;
                eval_next_both(A, B, C, k, S, &va, &ve);
                int cur = (mode == 0) ? va : ve;
                evaluations++;
                if (cur > gmax) gmax = cur;
                if (cur > target) {
                    printf("Seed exceeds target for mode=%d k=%d restart=%d: %d > %d\n",
                           mode, k, r, cur, target);
                    return EXIT_FAILURE;
                }
                for (int step = 0; step < 500; step++) {
                    int64_t nA[3], nB[8], nC[8];
                    memcpy(nA, A, sizeof(A)); memcpy(nB, B, sizeof(B)); memcpy(nC, C, sizeof(C));
                    int which = xorshift64() % 3;
                    int64_t *arr = (which == 0) ? nA : (which == 1 ? nB : nC);
                    int len = (which == 0) ? 3 : (which == 1 ? k : k+2);
                    int i = xorshift64() % len;
                    int j = (i + 1 + (xorshift64() % (len - 1))) % len;
                    int64_t delta = (int64_t)(arr[i] * ((step%3==0)?(0.001+0.05*rand01()):(0.01+0.6*rand01())));
                    if (delta < 1) delta = 1;
                    if (arr[i] - delta >= 1) {
                        arr[i] -= delta; arr[j] += delta;
                        eval_next_both(nA, nB, nC, k, S, &va, &ve);
                        evaluations++;
                        int val = (mode == 0) ? va : ve;
                        double temp = 1.2 * (1.0 - (double)step / 500.0) + 0.05;
                        if (val >= cur || rand01() < exp((val - cur) / temp)) {
                            memcpy(A, nA, sizeof(A)); memcpy(B, nB, sizeof(B)); memcpy(C, nC, sizeof(C));
                            cur = val;
                            if (cur > gmax) gmax = cur;
                            if (cur > target) {
                                printf("VIOLATION mode=%s k=%d (reg=%d): all=%d, even=%d (target=%d)\n",
                                       mode==0?"N_ext_all":"N_ext_even", k, reg, va, ve, target);
                                printf("  A=[%" PRId64 ",%" PRId64 ",%" PRId64 "]\n", A[0], A[1], A[2]);
                                printf("  B=["); for(int t=0;t<k;t++) printf("%lld%s",(long long)B[t],t+1<k?",":"]\n");
                                printf("  C=["); for(int t=0;t<k+2;t++) printf("%lld%s",(long long)C[t],t+1<k+2?",":"]\n");
                                violated = 1; break;
                            }
                        }
                    }
                }
            }
            if (violated) return EXIT_FAILURE;
            printf("mode=%-10s k=%d: %d evaluations -> global_max = %d (target <= %d)\n",
                                  mode==0?"N_ext_all":"N_ext_even", k, evaluations, gmax, target);
        }
    }
    return 0;
}
