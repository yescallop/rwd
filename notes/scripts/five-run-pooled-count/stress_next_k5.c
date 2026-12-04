#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <string.h>

// Fast C adversarial SA stress tester for N_ext (target <= 210) and N_ext_even (target <= 105) at k = 5!
static uint64_t rng_state = 98765432101234567ULL;
static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    return rng_state = x;
}
static inline double rand_u01(void) {
    return (xorshift64() >> 11) * (1.0 / 9007199254740992.0);
}
static void norm_vec(double *v, int n) {
    double s = 0;
    for (int i = 0; i < n; i++) { if (v[i] < 1e-9) v[i] = 1e-9; s += v[i]; }
    for (int i = 0; i < n; i++) v[i] /= s;
}

static const int PERMS6[6][3] = {
    {0,1,2}, {1,2,0}, {2,0,1}, // even
    {0,2,1}, {2,1,0}, {1,0,2}  // odd
};

static int eval_next_k5(const double a[3], const double b[5], const double c[7], int *out_even) {
    int tot_all = 0, tot_even = 0;
    for (int e1 = 0; e1 < 7; e1++) {
        for (int e2 = e1 + 1; e2 < 7; e2++) {
            int bgaps[5], nb = 0;
            for (int g = 0; g < 7; g++) if (g != e1 && g != e2) bgaps[nb++] = g;
            for (int rot = 0; rot < 5; rot++) {
                int bat[7];
                for (int g = 0; g < 7; g++) bat[g] = -1;
                for (int t = 0; t < 5; t++) bat[bgaps[(rot + t) % 5]] = t;
                double v = 0.0, best_v = -1e9;
                int g_ba = -1;
                double vb[7];
                for (int g = 0; g < 7; g++) {
                    v -= c[g];
                    if (bat[g] >= 0) {
                        v += b[bat[g]];
                        vb[g] = v;
                        if (v > best_v) { best_v = v; g_ba = g; }
                    }
                }
                // Check near-tie on global max
                for (int t = 0; t < 5; t++) {
                    int g = bgaps[t];
                    if (g != g_ba && fabs(vb[g] - best_v) < 1e-12) return -1;
                }
                int g1 = -1, g2 = -1;
                for (int d = 1; d < 7; d++) {
                    int g = (g_ba + d) % 7;
                    if (g == e1 || g == e2) { if (g1 < 0) g1 = g; else g2 = g; }
                }
                v = 0.0; double Sc = 0.0;
                int arc = 1;
                double v_g1 = 0, v_g2 = 0, C1 = 0, C12 = 0;
                double C2_fwd = 2.0, C3_fwd = 2.0, first_g1_g3 = -1.0;
                for (int d = 1; d < 7; d++) {
                    int g = (g_ba + d) % 7;
                    v -= c[g]; Sc += c[g];
                    if (g == g1) { v_g1 = v; C1 = Sc; arc = 2; }
                    else if (g == g2) { v_g2 = v; C12 = Sc; arc = 3; }
                    else {
                        double v0 = v; v += b[bat[g]];
                        if (arc == 2) {
                            if (fabs(v0 - v_g1) < 1e-12 || fabs(v - v_g1) < 1e-12) return -1;
                            if (v0 < v_g1 && v_g1 < v && Sc - C1 < C2_fwd) C2_fwd = Sc - C1;
                        }
                        if (arc == 3) {
                            if (fabs(v0 - v_g2) < 1e-12 || fabs(v - v_g2) < 1e-12) return -1;
                            if (v0 < v_g2 && v_g2 < v && Sc - C12 < C3_fwd) C3_fwd = Sc - C12;
                            if (v_g2 < v_g1 && first_g1_g3 < 0) {
                                if (fabs(v0 - v_g1) < 1e-12 || fabs(v - v_g1) < 1e-12) return -1;
                                if (v0 < v_g1 && v_g1 < v) first_g1_g3 = Sc;
                            }
                        }
                    }
                }
                if (fabs(v_g1 - v_g2) < 1e-12) return -1;
                if (1.0 - C12 < C3_fwd) C3_fwd = 1.0 - C12;
                if (v_g2 < v_g1 && first_g1_g3 < 0) first_g1_g3 = 1.0;
                double C1_ext = C1 + ((v_g2 < v_g1) ? (1.0 - first_g1_g3) : 0.0);
                for (int pi = 0; pi < 6; pi++) {
                    double x = a[PERMS6[pi][0]], y = a[PERMS6[pi][1]], z = a[PERMS6[pi][2]];
                    if (fabs(x - C1_ext) < 1e-12 || fabs(y - C2_fwd) < 1e-12 || fabs(z - C3_fwd) < 1e-12) return -1;
                    if (x > C1_ext && y < C2_fwd && z < C3_fwd) {
                        tot_all++;
                        if (pi < 3) tot_even++;
                    }
                }
            }
        }
    }
    *out_even = tot_even;
    return tot_all;
}

int main(void) {
    double a0[3] = {28369228e-8, 27683819e-8, 43946953e-8};
    double b0[5] = {90904316e-8, 8866829e-8, 76278e-8, 76285e-8, 76292e-8};
    double c0[7] = {7627185e-8, 14632287e-8, 12240732e-8, 10253039e-8, 10106474e-8, 14658814e-8, 30481469e-8};
    int ev0 = 0, al0 = eval_next_k5(a0, b0, c0, &ev0);
    printf("Note 014 k=5 witness: N_ext=%d/210, N_ext_even=%d/105\n", al0, ev0);

    for (int mode = 0; mode < 2; mode++) { // 0 = maximize N_ext, 1 = maximize N_ext_even
        int target = (mode == 0) ? 210 : 105;
        int gmax = 0, viol = 0, evals = 0;
        for (int restart = 0; restart < 300; restart++) {
            double a[3], b[5], c[7];
            int reg = restart % 4;
            if (reg == 0) {
                // r=1 biased: 2 medium B's + 3 small B's
                a[0] = 0.70 + 0.25*rand_u01(); a[1] = 0.02 + 0.20*rand_u01(); a[2] = 0.01 + 0.15*rand_u01();
                b[0] = 0.45 + 0.25*rand_u01(); b[1] = 0.15 + 0.25*rand_u01();
                for (int i=2;i<5;i++) b[i] = 0.02 + 0.15*rand_u01();
                for (int i=0;i<7;i++) c[i] = 0.04 + 0.25*rand_u01();
            } else if (reg == 1) {
                for (int i=0;i<3;i++) a[i] = exp(rand_u01()*7.0 - 3.5);
                for (int i=0;i<5;i++) b[i] = exp(rand_u01()*7.0 - 3.5);
                for (int i=0;i<7;i++) c[i] = exp(rand_u01()*7.0 - 3.5);
            } else if (reg == 2) {
                memcpy(a, a0, sizeof(a)); memcpy(b, b0, sizeof(b)); memcpy(c, c0, sizeof(c));
            } else {
                for (int i=0;i<3;i++) a[i] = rand_u01() + 0.05;
                for (int i=0;i<5;i++) b[i] = rand_u01() + 0.05;
                for (int i=0;i<7;i++) c[i] = rand_u01() + 0.05;
            }
            norm_vec(a, 3); norm_vec(b, 5); norm_vec(c, 7);
            int ev = 0, al = eval_next_k5(a, b, c, &ev);
            if (al < 0) continue;
            int cur = (mode == 0) ? al : ev;
            for (int step = 0; step < 800; step++) {
                double na[3], nb[5], nc[7];
                memcpy(na, a, sizeof(a)); memcpy(nb, b, sizeof(b)); memcpy(nc, c, sizeof(c));
                double sc = 0.4 * exp(-3.5 * step / 800.0);
                int w = xorshift64() % 3;
                if (w == 0) { na[xorshift64()%3] *= exp((rand_u01()*2-1)*sc); norm_vec(na, 3); }
                else if (w == 1) { nb[xorshift64()%5] *= exp((rand_u01()*2-1)*sc); norm_vec(nb, 5); }
                else { nc[xorshift64()%7] *= exp((rand_u01()*2-1)*sc); norm_vec(nc, 7); }
                int nev = 0, nal = eval_next_k5(na, nb, nc, &nev);
                evals++;
                if (nal < 0) continue;
                int ns = (mode == 0) ? nal : nev;
                if (ns > gmax) gmax = ns;
                if (ns > target) {
                    viol++;
                    printf("VIOLATION mode=%d! N_ext=%d/210, N_ext_even=%d/105\n", mode, nal, nev);
                    printf("  A: %.9f %.9f %.9f\n", na[0], na[1], na[2]);
                    printf("  B: %.9f %.9f %.9f %.9f %.9f\n", nb[0], nb[1], nb[2], nb[3], nb[4]);
                    printf("  C: %.9f %.9f %.9f %.9f %.9f %.9f %.9f\n", nc[0], nc[1], nc[2], nc[3], nc[4], nc[5], nc[6]);
                    break;
                }
                double T = 1.5 * exp(-3.0 * step / 800.0);
                if (ns >= cur || rand_u01() < exp((ns - cur) / T)) {
                    memcpy(a, na, sizeof(a)); memcpy(b, nb, sizeof(b)); memcpy(c, nc, sizeof(c));
                    cur = ns;
                }
            }
            if (viol) break;
        }
        printf("Mode %d (%s): %d evals, max=%d/%d, violations=%d\n",
               mode, mode==0?"N_ext":"N_ext_even", evals, gmax, target, viol);
    }
    return 0;
}
