#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

typedef __int128 i128;
typedef struct { int64_t x, y; } Vec;

static inline i128 cross2(i128 ax, i128 ay, i128 bx, i128 by) { return ax * by - ay * bx; }
int64_t exact_simple_count(int n, const int64_t *sx, const int64_t *sy);

static int64_t count_simple(int n, const Vec *steps) {
    int64_t xs[12], ys[12];
    for (int i = 0; i < n; i++) {
        xs[i] = steps[i].x;
        ys[i] = steps[i].y;
    }
    return exact_simple_count(n, xs, ys);
}

static int half_plane(Vec v) { return (v.y > 0 || (v.y == 0 && v.x > 0)) ? 0 : 1; }
static const Vec *g_sort_steps;
static int cmp_angle(const void *pa, const void *pb) {
    int a = *(const int *)pa, b = *(const int *)pb;
    Vec va = g_sort_steps[a], vb = g_sort_steps[b];
    int ha = half_plane(va), hb = half_plane(vb);
    if (ha != hb) return ha - hb;
    i128 cr = cross2(va.x, va.y, vb.x, vb.y);
    if (cr > 0) return -1;
    if (cr < 0) return 1;
    return a - b;
}
static int analyze_depth(int n, const Vec *steps, int *ord, int markings[][3], int *num_markings) {
    for (int i = 0; i < n; i++) {
        if (steps[i].x == 0 && steps[i].y == 0) return -1;
        for (int j = i + 1; j < n; j++)
            if (cross2(steps[i].x, steps[i].y, steps[j].x, steps[j].y) == 0) return -1;
        ord[i] = i;
    }
    g_sort_steps = steps;
    qsort(ord, n, sizeof(int), cmp_angle);
    int min_d = n;
    *num_markings = 0;
    for (int p = 0; p < n; p++) {
        Vec u = steps[ord[p]];
        int c_pos = 0, c_neg = 0;
        for (int q = 0; q < n; q++) {
            if (q == p) continue;
            if (cross2(u.x, u.y, steps[ord[q]].x, steps[ord[q]].y) > 0) c_pos++;
            else c_neg++;
        }
        if (c_pos < min_d) min_d = c_pos;
        if (c_neg < min_d) min_d = c_neg;
    }
    if (min_d != 3) return min_d;
    for (int p = 0; p < n; p++) {
        int a = ord[p], b = ord[(p + 1) % n], c = ord[(p + 2) % n];
        int prev = ord[(p + n - 1) % n], next = ord[(p + 3) % n];
        if (cross2(steps[a].x, steps[a].y, steps[c].x, steps[c].y) <= 0) continue;
        if (cross2(steps[a].x, steps[a].y, steps[b].x, steps[b].y) <= 0) continue;
        if (cross2(steps[b].x, steps[b].y, steps[c].x, steps[c].y) <= 0) continue;
        if (cross2(steps[next].x, steps[next].y, steps[prev].x, steps[prev].y) <= 0) continue;
        int ok = 1;
        for (int q = 3; q < n; q++) {
            int r = ord[(p + q) % n];
            if (r != next && cross2(steps[next].x, steps[next].y, steps[r].x, steps[r].y) <= 0) { ok = 0; break; }
            if (r != prev && cross2(steps[r].x, steps[r].y, steps[prev].x, steps[prev].y) <= 0) { ok = 0; break; }
        }
        if (ok) {
            markings[*num_markings][0] = a;
            markings[*num_markings][1] = b;
            markings[*num_markings][2] = c;
            (*num_markings)++;
        }
    }
    return min_d;
}
static int absorb(int n, const Vec *steps, int k, int i, int j, Vec *out) {
    i128 D = cross2(steps[i].x, steps[i].y, steps[j].x, steps[j].y);
    if (D <= 0) return 0;
    i128 num_a = cross2(steps[k].x, steps[k].y, steps[j].x, steps[j].y);
    i128 num_b = cross2(steps[i].x, steps[i].y, steps[k].x, steps[k].y);
    if (num_a <= 0 || num_b <= 0) return 0;
    i128 g = D, t = num_a;
    while (t) { i128 r = g % t; g = t; t = r; }
    t = num_b;
    while (t) { i128 r = g % t; g = t; t = r; }
    i128 Ds = D / g, as = num_a / g, bs = num_b / g;
    int idx = 0;
    for (int r = 0; r < n; r++) {
        if (r == k) continue;
        i128 scale = (r == i) ? (Ds + as) : ((r == j) ? (Ds + bs) : Ds);
        i128 nx = scale * steps[r].x, ny = scale * steps[r].y;
        if (nx > 4000000000000000000LL || nx < -4000000000000000000LL ||
            ny > 4000000000000000000LL || ny < -4000000000000000000LL) return 0;
        out[idx++] = (Vec){(int64_t)nx, (int64_t)ny};
    }
    return 1;
}

static uint64_t rng_state = 7777777777777ULL;
static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    return rng_state = x;
}
static inline double rand_u01(void) { return (xorshift64() >> 11) * (1.0 / 9007199254740992.0); }

int main(void) {
    const int n = 9;
    // Seed the union-average and minimum-of-marking-maxima searches from P9.
    Vec p9[9] = {{-1, 0}, {25, -2}, {333, -386}, {4, -2}, {457, -1495}, {5, -3}, {-650, 1669}, {-45, 34}, {-128, 185}};

    double best_avg_union = 1e9, best_min_maxM = 1e9, best_unique_avg = 1e9;
    Vec best_u_s[9], best_mm_s[9], best_uq_s[9];

    for (int restart = 0; restart < 30; restart++) {
        Vec cur[9];
        memcpy(cur, p9, sizeof(p9));
        if (restart > 0) {
            // Perturb with proportional noise
            for (int t = 0; t < 20; t++) {
                int i = xorshift64() % n;
                int j = (i + 1 + xorshift64() % (n - 1)) % n;
                int64_t mag = llabs(cur[i].x) + llabs(cur[i].y) + 10;
                int64_t sc = mag / 4 + 2;
                int64_t dx = (int64_t)(xorshift64() % (2 * sc + 1)) - sc;
                int64_t dy = (int64_t)(xorshift64() % (2 * sc + 1)) - sc;
                cur[i].x += dx; cur[i].y += dy;
                cur[j].x -= dx; cur[j].y -= dy;
            }
        }
        int ord[12], mks[12][3], nm = 0;
        if (analyze_depth(n, cur, ord, mks, &nm) != 3 || nm == 0) {
            memcpy(cur, p9, sizeof(p9));
            analyze_depth(n, cur, ord, mks, &nm);
        }

        double cur_sc = 10.0;
        for (int step = 0; step < 300; step++) {
            Vec cand[9];
            memcpy(cand, cur, sizeof(cur));
            int i = xorshift64() % n;
            int j = (i + 1 + xorshift64() % (n - 1)) % n;
            int64_t mag = llabs(cand[i].x) + llabs(cand[i].y) + 5;
            int64_t sc = (step < 150) ? (mag / 3 + 3) : (mag / 10 + 1);
            if (sc > 5000) sc = 5000;
            int64_t dx = (int64_t)(xorshift64() % (2 * sc + 1)) - sc;
            int64_t dy = (int64_t)(xorshift64() % (2 * sc + 1)) - sc;
            cand[i].x += dx; cand[i].y += dy;
            cand[j].x -= dx; cand[j].y -= dy;

            int d = analyze_depth(n, cand, ord, mks, &nm);
            if (d != 3 || nm == 0) continue;

            int pos_of[12], in_u[12] = {0};
            for (int p = 0; p < n; p++) pos_of[ord[p]] = p;
            for (int m = 0; m < nm; m++) for (int t = 0; t < 3; t++) in_u[mks[m][t]] = 1;

            int64_t c0 = count_simple(n, cand);
            if (c0 == 0) continue;
            double ratio[12];
            int ok = 1;
            for (int k = 0; k < n; k++) {
                if (!in_u[k]) continue;
                int p = pos_of[k];
                Vec s2[12];
                if (!absorb(n, cand, k, ord[(p + n - 1) % n], ord[(p + 1) % n], s2)) { ok = 0; break; }
                ratio[k] = (double)((n - 2) * count_simple(n - 1, s2)) / (double)c0;
            }
            if (!ok) continue;

            double sum_u = 0.0; int cnt_u = 0;
            for (int k = 0; k < n; k++) if (in_u[k]) { sum_u += ratio[k]; cnt_u++; }
            double avg_u = sum_u / cnt_u;

            double min_maxM = 1e9, min_avgM = 1e9;
            for (int m = 0; m < nm; m++) {
                double mx = 0.0, sm = 0.0;
                for (int t = 0; t < 3; t++) {
                    if (ratio[mks[m][t]] > mx) mx = ratio[mks[m][t]];
                    sm += ratio[mks[m][t]];
                }
                if (mx < min_maxM) min_maxM = mx;
                if (sm / 3.0 < min_avgM) min_avgM = sm / 3.0;
            }

            if (avg_u < best_avg_union) { best_avg_union = avg_u; memcpy(best_u_s, cand, sizeof(cand)); }
            if (min_maxM < best_min_maxM) { best_min_maxM = min_maxM; memcpy(best_mm_s, cand, sizeof(cand)); }
            if (nm == 1 && avg_u < best_unique_avg) { best_unique_avg = avg_u; memcpy(best_uq_s, cand, sizeof(cand)); }

            // Objective: push avg_u down, with small bonus for fewer markings
            double obj = (restart % 2 == 0) ? (avg_u + 0.05 * (nm - 1)) : min_maxM;
            double temp = 0.04 * (1.0 - (double)step / 300.0) + 0.002;
            if (obj <= cur_sc || rand_u01() < exp((cur_sc - obj) / temp)) {
                cur_sc = obj;
                memcpy(cur, cand, sizeof(cand));
            }
        }
    }
    printf("best_avg_union  = %.6f\n", best_avg_union);
    for (int i = 0; i < n; i++) printf("(%lld,%lld)%s", (long long)best_u_s[i].x, (long long)best_u_s[i].y, i+1<n?", ":"\n");
    printf("best_unique_avg = %.6f\n", best_unique_avg);
    if (best_unique_avg < 1e8)
        for (int i = 0; i < n; i++) printf("(%lld,%lld)%s", (long long)best_uq_s[i].x, (long long)best_uq_s[i].y, i+1<n?", ":"\n");
    printf("best_min_maxM   = %.6f\n", best_min_maxM);
    for (int i = 0; i < n; i++) printf("(%lld,%lld)%s", (long long)best_mm_s[i].x, (long long)best_mm_s[i].y, i+1<n?", ":"\n");
    return 0;
}
