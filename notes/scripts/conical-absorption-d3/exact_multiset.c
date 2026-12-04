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

typedef struct {
    int n;
    int m;
    int64_t tx[32];
    int64_t ty[32];
    int rem[32];
    int first_type;
    int prev_type;
    i128 vx[32];
    i128 vy[32];
    int64_t simple_words;
} MsCtx;

static void dfs_ms(MsCtx *ctx, int depth) {
    int n = ctx->n;
    int prev_t = ctx->prev_type;
    i128 px = ctx->vx[depth], py = ctx->vy[depth];

    if (depth == n - 1) {
        int last_t = -1;
        for (int t = 0; t < ctx->m; t++) {
            if (ctx->rem[t] > 0) { last_t = t; break; }
        }
        // Check backtracking with prev_t and first_type
        if (cross2(ctx->tx[prev_t], ctx->ty[prev_t], ctx->tx[last_t], ctx->ty[last_t]) == 0 &&
            dot2(ctx->tx[prev_t], ctx->ty[prev_t], ctx->tx[last_t], ctx->ty[last_t]) < 0) {
            return;
        }
        int ft = ctx->first_type;
        if (cross2(ctx->tx[last_t], ctx->ty[last_t], ctx->tx[ft], ctx->ty[ft]) == 0 &&
            dot2(ctx->tx[last_t], ctx->ty[last_t], ctx->tx[ft], ctx->ty[ft]) < 0) {
            return;
        }
        for (int j = 1; j <= n - 3; j++) {
            if (seg_intersect(px, py, ctx->vx[0], ctx->vy[0],
                              ctx->vx[j], ctx->vy[j], ctx->vx[j + 1], ctx->vy[j + 1])) {
                return;
            }
        }
        ctx->simple_words++;
        return;
    }

    for (int t = 0; t < ctx->m; t++) {
        if (ctx->rem[t] == 0) continue;
        // Check backtracking with prev_t
        if (cross2(ctx->tx[prev_t], ctx->ty[prev_t], ctx->tx[t], ctx->ty[t]) == 0 &&
            dot2(ctx->tx[prev_t], ctx->ty[prev_t], ctx->tx[t], ctx->ty[t]) < 0) {
            continue;
        }
        i128 nx = px + ctx->tx[t];
        i128 ny = py + ctx->ty[t];
        // New segment (px,py)->(nx,ny) must not intersect earlier non-adjacent segments
        int bad = 0;
        for (int j = 0; j <= depth - 2; j++) {
            if (seg_intersect(px, py, nx, ny,
                              ctx->vx[j], ctx->vy[j], ctx->vx[j + 1], ctx->vy[j + 1])) {
                bad = 1;
                break;
            }
        }
        if (bad) continue;

        ctx->rem[t]--;
        ctx->vx[depth + 1] = nx;
        ctx->vy[depth + 1] = ny;
        ctx->prev_type = t;
        dfs_ms(ctx, depth + 1);
        ctx->prev_type = prev_t;
        ctx->rem[t]++;
    }
}

int64_t exact_simple_words(int n, int m, const int64_t *tx, const int64_t *ty, const int *counts, int first_type) {
    MsCtx ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.n = n;
    ctx.m = m;
    ctx.first_type = first_type;
    for (int t = 0; t < m; t++) {
        ctx.tx[t] = tx[t];
        ctx.ty[t] = ty[t];
        ctx.rem[t] = counts[t];
    }
    ctx.rem[first_type]--;
    ctx.vx[0] = 0;
    ctx.vy[0] = 0;
    ctx.vx[1] = tx[first_type];
    ctx.vy[1] = ty[first_type];
    ctx.prev_type = first_type;
    dfs_ms(&ctx, 1);
    return ctx.simple_words;
}
