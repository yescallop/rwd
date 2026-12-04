#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <string.h>
#include "k5_data.h"

static uint64_t rng_state = 20261205123456789ULL;
static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    return rng_state = x;
}
static inline double rand_u01(void) {
    return (xorshift64() >> 11) * (1.0 / 9007199254740992.0);
}

static inline int eval_op_d(Op op, const double *xv, const double *cs, int *tie) {
    if (op.kind == 0) return op.xi;
    double d = xv[op.xi] - cs[op.ci];
    if (fabs(d) < 1e-13) { *tie = 1; return 0; }
    return op.want_lt ? (d < 0.0) : (d > 0.0);
}

static int eval_1575(const double a[3], const double b[5], const double c[7], int *out_dbl) {
    double bv[10] = {
        b[0], b[1], b[2], b[3], b[4],
        b[0]+b[1], b[1]+b[2], b[2]+b[3], b[3]+b[4], b[4]+b[0]
    };
    double cs[35];
    for (int s = 0; s < 35; s++) {
        double v = 0.0;
        for (int k = 0; k < 7; k++) v += C_MAT35[s][k] * c[k];
        cs[s] = v;
    }
    int tie = 0;
    int tot_dbl = 0, tot_noab = 0;
    for (int p = 0; p < 105; p++) {
        int mvs[5], nmv = 0;
        for (int rb = 0; rb < 5; rb++) {
            const BProgEntry5 *e = &B_PROG5[p][rb];
            if (eval_op_d(e->ok[0], bv, cs, &tie) && eval_op_d(e->ok[1], bv, cs, &tie) &&
                eval_op_d(e->ok[2], bv, cs, &tie) && eval_op_d(e->ok[3], bv, cs, &tie)) {
                int m = 0;
                for (int bi = 0; bi < 8; bi++)
                    if (eval_op_d(e->b1[bi], bv, cs, &tie) && eval_op_d(e->b2[bi], bv, cs, &tie))
                        m |= (1 << bi);
                mvs[nmv++] = m;
            }
        }
        int mys[3], nmy = 0;
        for (int ra = 0; ra < 3; ra++) {
            const AProgEntry5 *e = &A_PROG5[p][ra];
            if (eval_op_d(e->ok[0], a, cs, &tie) && eval_op_d(e->ok[1], a, cs, &tie)) {
                int m = 0;
                for (int bi = 0; bi < 8; bi++)
                    if (eval_op_d(e->b1[bi], a, cs, &tie) && eval_op_d(e->b2[bi], a, cs, &tie))
                        m |= (1 << bi);
                mys[nmy++] = m;
            }
        }
        if (tie) return -1;
        tot_dbl += nmv * nmy;
        for (int i = 0; i < nmv; i++)
            for (int j = 0; j < nmy; j++)
                if ((mvs[i] & mys[j]) == 0) tot_noab++;
    }
    if (out_dbl) *out_dbl = tot_dbl;
    return tot_noab;
}

static void norm_vec(double *v, int n) {
    double s = 0;
    for (int i = 0; i < n; i++) { if (v[i] < 1e-9) v[i] = 1e-9; s += v[i]; }
    for (int i = 0; i < n; i++) v[i] /= s;
}

int main(void) {
    // Sanity check on note 014 k=5 witness
    double a0[3] = {28369228e-8, 27683819e-8, 43946953e-8};
    double b0[5] = {90904316e-8, 8866829e-8, 76278e-8, 76285e-8, 76292e-8};
    double c0[7] = {7627185e-8, 14632287e-8, 12240732e-8, 10253039e-8, 10106474e-8, 14658814e-8, 30481469e-8};
    int dbl0 = 0;
    int s0 = eval_1575(a0, b0, c0, &dbl0);
    printf("Note 014 k=5 witness: dbl=%d, dbl+noAB=%d (target <= 105)\n", dbl0, s0);

    int global_max = 0, violations = 0, evals = 0;
    int nontrivial_max = 0;
    double best_a[3], best_b[5], best_c[7];

    // 400 SA restarts x 1000 steps = 400,000 evaluations across 5 regimes
    for (int restart = 0; restart < 400; restart++) {
        double a[3], b[5], c[7];
        int reg = restart % 5;
        if (reg == 0) {
            // Seed near note 014 witness
            memcpy(a, a0, sizeof(a)); memcpy(b, b0, sizeof(b)); memcpy(c, c0, sizeof(c));
        } else if (reg == 1) {
            // Log-uniform
            for (int i=0;i<3;i++) a[i] = exp(rand_u01()*8.0 - 4.0);
            for (int i=0;i<5;i++) b[i] = exp(rand_u01()*8.0 - 4.0);
            for (int i=0;i<7;i++) c[i] = exp(rand_u01()*8.0 - 4.0);
        } else if (reg == 2) {
            // Near-dominant A & B (like 015 k=4 3-thresh=61 witness)
            a[0] = 0.85; a[1] = 0.10 + 0.04*rand_u01(); a[2] = 0.02 + 0.03*rand_u01();
            b[0] = 0.72; for (int i=1;i<5;i++) b[i] = 0.02 + 0.12*rand_u01();
            for (int i=0;i<7;i++) c[i] = 0.05 + 0.25*rand_u01();
        } else if (reg == 3) {
            // 2-big B, 2-big A
            a[0] = 0.48; a[1] = 0.47; a[2] = 0.05;
            b[0] = 0.42; b[1] = 0.41; b[2] = 0.06; b[3] = 0.06; b[4] = 0.05;
            for (int i=0;i<7;i++) c[i] = exp(rand_u01()*4.0 - 2.0);
        } else {
            // Uniform
            for (int i=0;i<3;i++) a[i] = rand_u01() + 0.05;
            for (int i=0;i<5;i++) b[i] = rand_u01() + 0.05;
            for (int i=0;i<7;i++) c[i] = rand_u01() + 0.05;
        }
        norm_vec(a, 3); norm_vec(b, 5); norm_vec(c, 7);
        int cur_dbl = 0;
        int cur = eval_1575(a, b, c, &cur_dbl);
        if (cur < 0) continue;

        for (int step = 0; step < 1000; step++) {
            double na[3], nb[5], nc[7];
            memcpy(na, a, sizeof(a)); memcpy(nb, b, sizeof(b)); memcpy(nc, c, sizeof(c));
            double scale = 0.4 * exp(-3.5 * step / 1000.0);
            int which = xorshift64() % 3;
            if (which == 0) { int idx = xorshift64()%3; na[idx] *= exp((rand_u01()*2-1)*scale); norm_vec(na, 3); }
            else if (which == 1) { int idx = xorshift64()%5; nb[idx] *= exp((rand_u01()*2-1)*scale); norm_vec(nb, 5); }
            else { int idx = xorshift64()%7; nc[idx] *= exp((rand_u01()*2-1)*scale); norm_vec(nc, 7); }

            int ndbl = 0;
            int ns = eval_1575(na, nb, nc, &ndbl);
            evals++;
            if (ns < 0) continue;
            if (ns > global_max) {
                global_max = ns;
                memcpy(best_a, na, sizeof(na)); memcpy(best_b, nb, sizeof(nb)); memcpy(best_c, nc, sizeof(nc));
            }
            if (ns > 105) {
                violations++;
                printf("VIOLATION! score=%d (dbl=%d)\n", ns, ndbl);
                printf("  A: %.9f %.9f %.9f\n", na[0], na[1], na[2]);
                printf("  B: %.9f %.9f %.9f %.9f %.9f\n", nb[0], nb[1], nb[2], nb[3], nb[4]);
                printf("  C: %.9f %.9f %.9f %.9f %.9f %.9f %.9f\n", nc[0], nc[1], nc[2], nc[3], nc[4], nc[5], nc[6]);
                return 0;
            }
            if (ndbl > 105 && ns > nontrivial_max) nontrivial_max = ns;
            double T = 1.5 * exp(-3.0 * step / 1000.0);
            if (ns >= cur || rand_u01() < exp((ns - cur) / T)) {
                memcpy(a, na, sizeof(a)); memcpy(b, nb, sizeof(b)); memcpy(c, nc, sizeof(c));
                cur = ns; cur_dbl = ndbl;
            }
        }
    }
    printf("SA complete: %d evals, global_max=%d/105, nontrivial_max(dbl>105)=%d/105, violations=%d\n",
           evals, global_max, nontrivial_max, violations);
    return 0;
}
