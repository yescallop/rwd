#include <stdint.h>
#include <stdlib.h>
#include <string.h>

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

static inline int seg_intersect(i128 ax, i128 ay, i128 bx, i128 by,
                                i128 cx, i128 cy, i128 dx, i128 dy) {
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

int closed_tukey_depth(int n, const int64_t *sx, const int64_t *sy) {
    int best = n;
    for (int k = 0; k < n; k++) {
        int pos = 0, neg = 0;
        for (int i = 0; i < n; i++) {
            i128 c = cross2(sx[k], sy[k], sx[i], sy[i]);
            if (c > 0) pos++;
            else if (c < 0) neg++;
        }
        if (pos < best) best = pos;
        if (neg < best) best = neg;
    }
    return best;
}

static int is_contraction_simple(int n, const i128 *vx, const i128 *vy, int k) {
    int k1 = (k + 1 == n) ? 0 : (k + 1);
    int k2 = (k1 + 1 == n) ? 0 : (k1 + 1);
    i128 ax = vx[k], ay = vy[k];
    i128 bx = vx[k2], by = vy[k2];
    i128 dx = bx - ax, dy = by - ay;
    if (dx == 0 && dy == 0) return 0;

    int prev = (k == 0) ? (n - 1) : (k - 1);
    i128 px = vx[k] - vx[prev], py = vy[k] - vy[prev];
    if (cross2(px, py, dx, dy) == 0 && dot2(px, py, dx, dy) < 0) return 0;

    int next = (k2 + 1 == n) ? 0 : (k2 + 1);
    i128 nx = vx[next] - vx[k2], ny = vy[next] - vy[k2];
    if (cross2(dx, dy, nx, ny) == 0 && dot2(dx, dy, nx, ny) < 0) return 0;

    for (int j = 0; j < n; j++) {
        int j1 = (j + 1 == n) ? 0 : (j + 1);
        if (j == k || j == k1 || j == prev || j == k2) continue;
        if (seg_intersect(ax, ay, bx, by, vx[j], vy[j], vx[j1], vy[j1])) {
            return 0;
        }
    }
    return 1;
}

static i128 signed_area2(int n, const i128 *vx, const i128 *vy) {
    i128 a = 0;
    for (int k = 0; k < n; k++) {
        int k1 = (k + 1 == n) ? 0 : (k + 1);
        a += cross2(vx[k], vy[k], vx[k1], vy[k1]);
    }
    return a;
}

typedef struct {
    int n;
    const int64_t *sx;
    const int64_t *sy;
    int perm[20];
    i128 vx[20];
    i128 vy[20];
    int used[20];
    int64_t total_simple;
    int64_t *adj_cnt;
    int64_t *ear_cnt;
    int64_t *neg_cnt;
    int64_t *col_cnt;
    int64_t total_ears;
    int64_t total_negs;
    int64_t convex_count;
    int record_details;
} EnumCtx;

static void dfs_enum(EnumCtx *ctx, int depth) {
    int n = ctx->n;
    int prev_id = ctx->perm[depth - 1];
    i128 px = ctx->vx[depth], py = ctx->vy[depth];

    if (depth == n - 1) {
        int last = -1;
        for (int id = 1; id < n; id++) {
            if (!ctx->used[id]) { last = id; break; }
        }
        if (cross2(ctx->sx[prev_id], ctx->sy[prev_id], ctx->sx[last], ctx->sy[last]) == 0 &&
            dot2(ctx->sx[prev_id], ctx->sy[prev_id], ctx->sx[last], ctx->sy[last]) < 0) {
            return;
        }
        if (cross2(ctx->sx[last], ctx->sy[last], ctx->sx[0], ctx->sy[0]) == 0 &&
            dot2(ctx->sx[last], ctx->sy[last], ctx->sx[0], ctx->sy[0]) < 0) {
            return;
        }
        for (int j = 1; j <= n - 3; j++) {
            if (seg_intersect(px, py, ctx->vx[0], ctx->vy[0],
                              ctx->vx[j], ctx->vy[j], ctx->vx[j + 1], ctx->vy[j + 1])) {
                return;
            }
        }
        ctx->perm[n - 1] = last;
        ctx->total_simple++;
        if (!ctx->record_details) return;

        i128 area2 = signed_area2(n, ctx->vx, ctx->vy);
        int is_convex = 1;
        for (int k = 0; k < n; k++) {
            int k1 = (k + 1 == n) ? 0 : (k + 1);
            int a = ctx->perm[k];
            int b = ctx->perm[k1];
            int u = a < b ? a : b;
            int v = a < b ? b : a;
            int idx = u * n + v;
            ctx->adj_cnt[idx]++;
            i128 cr = cross2(ctx->sx[a], ctx->sy[a], ctx->sx[b], ctx->sy[b]);
            if (cr == 0) {
                ctx->col_cnt[idx]++;
            } else {
                if ((cr > 0 && area2 < 0) || (cr < 0 && area2 > 0)) {
                    is_convex = 0;
                }
                if (is_contraction_simple(n, ctx->vx, ctx->vy, k)) {
                    i128 area2_prime = area2 - cr;
                    int s_cr = sgn128(cr);
                    int s_ap = sgn128(area2_prime);
                    if (s_cr * s_ap > 0) {
                        ctx->ear_cnt[idx]++;
                        ctx->total_ears++;
                    } else if (s_cr * s_ap < 0) {
                        ctx->neg_cnt[idx]++;
                        ctx->total_negs++;
                    }
                }
            }
        }
        if (is_convex) ctx->convex_count++;
        return;
    }

    for (int id = 1; id < n; id++) {
        if (ctx->used[id]) continue;
        if (cross2(ctx->sx[prev_id], ctx->sy[prev_id], ctx->sx[id], ctx->sy[id]) == 0 &&
            dot2(ctx->sx[prev_id], ctx->sy[prev_id], ctx->sx[id], ctx->sy[id]) < 0) {
            continue;
        }
        i128 nx = px + (i128)ctx->sx[id];
        i128 ny = py + (i128)ctx->sy[id];
        int ok = 1;
        for (int j = 0; j <= depth - 2; j++) {
            if (seg_intersect(px, py, nx, ny,
                              ctx->vx[j], ctx->vy[j], ctx->vx[j + 1], ctx->vy[j + 1])) {
                ok = 0;
                break;
            }
        }
        if (!ok) continue;

        ctx->used[id] = 1;
        ctx->perm[depth] = id;
        ctx->vx[depth + 1] = nx;
        ctx->vy[depth + 1] = ny;
        dfs_enum(ctx, depth + 1);
        ctx->used[id] = 0;
    }
}

int64_t exact_simple_count(int n, const int64_t *sx, const int64_t *sy) {
    EnumCtx ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.n = n;
    ctx.sx = sx;
    ctx.sy = sy;
    ctx.record_details = 0;
    ctx.perm[0] = 0;
    ctx.used[0] = 1;
    ctx.vx[0] = 0; ctx.vy[0] = 0;
    ctx.vx[1] = (i128)sx[0]; ctx.vy[1] = (i128)sy[0];
    dfs_enum(&ctx, 1);
    return ctx.total_simple;
}

void exact_pair_chord_stats(int n, const int64_t *sx, const int64_t *sy,
                            int64_t *summary_out,
                            int64_t *adj_cnt, int64_t *ear_cnt,
                            int64_t *neg_cnt, int64_t *col_cnt) {
    memset(adj_cnt, 0, sizeof(int64_t) * n * n);
    memset(ear_cnt, 0, sizeof(int64_t) * n * n);
    memset(neg_cnt, 0, sizeof(int64_t) * n * n);
    memset(col_cnt, 0, sizeof(int64_t) * n * n);

    EnumCtx ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.n = n;
    ctx.sx = sx;
    ctx.sy = sy;
    ctx.adj_cnt = adj_cnt;
    ctx.ear_cnt = ear_cnt;
    ctx.neg_cnt = neg_cnt;
    ctx.col_cnt = col_cnt;
    ctx.record_details = 1;
    ctx.perm[0] = 0;
    ctx.used[0] = 1;
    ctx.vx[0] = 0; ctx.vy[0] = 0;
    ctx.vx[1] = (i128)sx[0]; ctx.vy[1] = (i128)sy[0];

    dfs_enum(&ctx, 1);

    summary_out[0] = ctx.total_simple;
    summary_out[1] = ctx.total_ears;
    summary_out[2] = ctx.total_negs;
    summary_out[3] = ctx.convex_count;
}

static inline uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

int64_t mc_simple_count(int n, const int64_t *sx, const int64_t *sy,
                        int64_t n_samples, uint64_t seed) {
    int perm[512];
    i128 vx[512], vy[512];
    for (int i = 0; i < n; i++) perm[i] = i;
    uint64_t rng = seed;
    int64_t hits = 0;
    for (int64_t s = 0; s < n_samples; s++) {
        for (int i = n - 1; i >= 2; i--) {
            int j = 1 + (int)(splitmix64(&rng) % (uint64_t)i);
            int tmp = perm[i]; perm[i] = perm[j]; perm[j] = tmp;
        }
        int ok = 1;
        for (int k = 0; k < n; k++) {
            int a = perm[k], b = perm[(k + 1 == n) ? 0 : (k + 1)];
            if (cross2(sx[a], sy[a], sx[b], sy[b]) == 0 &&
                dot2(sx[a], sy[a], sx[b], sy[b]) < 0) {
                ok = 0; break;
            }
        }
        if (!ok) continue;
        vx[0] = 0; vy[0] = 0;
        for (int k = 0; k < n - 1; k++) {
            int a = perm[k];
            vx[k + 1] = vx[k] + (i128)sx[a];
            vy[k + 1] = vy[k] + (i128)sy[a];
        }
        for (int i = 0; i < n && ok; i++) {
            int i1 = (i + 1 == n) ? 0 : (i + 1);
            for (int j = i + 2; j < n; j++) {
                if (i == 0 && j == n - 1) continue;
                int j1 = (j + 1 == n) ? 0 : (j + 1);
                if (seg_intersect(vx[i], vy[i], vx[i1], vy[i1],
                                  vx[j], vy[j], vx[j1], vy[j1])) {
                    ok = 0; break;
                }
            }
        }
        if (ok) hits++;
    }
    return hits;
}

void mc_pair_chord_stats(int n, const int64_t *sx, const int64_t *sy,
                         int64_t n_samples, uint64_t seed,
                         int64_t *summary_out,
                         int64_t *adj_cnt, int64_t *ear_cnt,
                         int64_t *neg_cnt, int64_t *col_cnt) {
    memset(adj_cnt, 0, sizeof(int64_t) * n * n);
    memset(ear_cnt, 0, sizeof(int64_t) * n * n);
    memset(neg_cnt, 0, sizeof(int64_t) * n * n);
    memset(col_cnt, 0, sizeof(int64_t) * n * n);

    int perm[512];
    i128 vx[512], vy[512];
    for (int i = 0; i < n; i++) perm[i] = i;

    uint64_t rng = seed;
    int64_t total_simple = 0, total_ears = 0, total_negs = 0, convex_cnt = 0;

    for (int64_t s = 0; s < n_samples; s++) {
        for (int i = n - 1; i >= 2; i--) {
            int j = 1 + (int)(splitmix64(&rng) % (uint64_t)i);
            int tmp = perm[i]; perm[i] = perm[j]; perm[j] = tmp;
        }
        int ok = 1;
        for (int k = 0; k < n; k++) {
            int a = perm[k], b = perm[(k + 1 == n) ? 0 : (k + 1)];
            if (cross2(sx[a], sy[a], sx[b], sy[b]) == 0 &&
                dot2(sx[a], sy[a], sx[b], sy[b]) < 0) {
                ok = 0; break;
            }
        }
        if (!ok) continue;
        vx[0] = 0; vy[0] = 0;
        for (int k = 0; k < n - 1; k++) {
            int a = perm[k];
            vx[k + 1] = vx[k] + (i128)sx[a];
            vy[k + 1] = vy[k] + (i128)sy[a];
        }
        for (int i = 0; i < n && ok; i++) {
            int i1 = (i + 1 == n) ? 0 : (i + 1);
            for (int j = i + 2; j < n; j++) {
                if (i == 0 && j == n - 1) continue;
                int j1 = (j + 1 == n) ? 0 : (j + 1);
                if (seg_intersect(vx[i], vy[i], vx[i1], vy[i1],
                                  vx[j], vy[j], vx[j1], vy[j1])) {
                    ok = 0; break;
                }
            }
        }
        if (!ok) continue;

        total_simple++;
        i128 area2 = signed_area2(n, vx, vy);
        int is_convex = 1;
        for (int k = 0; k < n; k++) {
            int k1 = (k + 1 == n) ? 0 : (k + 1);
            int a = perm[k], b = perm[k1];
            int u = a < b ? a : b;
            int v = a < b ? b : a;
            int idx = u * n + v;
            adj_cnt[idx]++;
            i128 cr = cross2(sx[a], sy[a], sx[b], sy[b]);
            if (cr == 0) {
                col_cnt[idx]++;
            } else {
                if ((cr > 0 && area2 < 0) || (cr < 0 && area2 > 0)) is_convex = 0;
                if (is_contraction_simple(n, vx, vy, k)) {
                    i128 area2_prime = area2 - cr;
                    int s_cr = sgn128(cr);
                    int s_ap = sgn128(area2_prime);
                    if (s_cr * s_ap > 0) {
                        ear_cnt[idx]++;
                        total_ears++;
                    } else if (s_cr * s_ap < 0) {
                        neg_cnt[idx]++;
                        total_negs++;
                    }
                }
            }
        }
        if (is_convex) convex_cnt++;
    }
    summary_out[0] = total_simple;
    summary_out[1] = total_ears;
    summary_out[2] = total_negs;
    summary_out[3] = convex_cnt;
}
