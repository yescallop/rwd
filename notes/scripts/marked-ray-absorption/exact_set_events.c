/* Exact set-level simple cyclic order bitmask for n <= 9 (at most 8! = 40320 orders).
 * Uses Lehmer-code indexing of permutations of {1..n-1} with label 0 fixed at position 0.
 * Arithmetic uses __int128 to avoid overflow on large rational-cleared coordinates.
 */
#include <stdint.h>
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
    i128 minx = ax < bx ? ax : bx, maxx = ax > bx ? ax : bx;
    i128 miny = ay < by ? ay : by, maxy = ay > by ? ay : by;
    return (px >= minx && px <= maxx && py >= miny && py <= maxy);
}

static inline int seg_intersect(i128 ax, i128 ay, i128 bx, i128 by,
                                i128 cx, i128 cy, i128 dx, i128 dy) {
    i128 ab_minx = ax < bx ? ax : bx, ab_maxx = ax > bx ? ax : bx;
    i128 cd_minx = cx < dx ? cx : dx, cd_maxx = cx > dx ? cx : dx;
    if (ab_maxx < cd_minx || cd_maxx < ab_minx) return 0;
    i128 ab_miny = ay < by ? ay : by, ab_maxy = ay > by ? ay : by;
    i128 cd_miny = cy < dy ? cy : dy, cd_maxy = cy > dy ? cy : dy;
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
    const int64_t *sx;
    const int64_t *sy;
    int perm[12];
    int used[12];
    i128 vx[12];
    i128 vy[12];
    int fact[12];
    uint8_t *bits;
    int64_t count;
} MaskCtx;

static void dfs_mask(MaskCtx *ctx, int depth, int rank) {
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
        ctx->bits[rank] = 1;
        ctx->count++;
        return;
    }

    int rem_idx = 0;
    int stride = ctx->fact[n - 1 - depth];
    for (int id = 1; id < n; id++) {
        if (ctx->used[id]) continue;
        int next_rank = rank + rem_idx * stride;
        rem_idx++;

        if (cross2(ctx->sx[prev_id], ctx->sy[prev_id], ctx->sx[id], ctx->sy[id]) == 0 &&
            dot2(ctx->sx[prev_id], ctx->sy[prev_id], ctx->sx[id], ctx->sy[id]) < 0) {
            continue;
        }
        i128 nx = px + ctx->sx[id], ny = py + ctx->sy[id];
        int bad = 0;
        for (int j = 0; j <= depth - 2; j++) {
            if (seg_intersect(px, py, nx, ny,
                              ctx->vx[j], ctx->vy[j], ctx->vx[j + 1], ctx->vy[j + 1])) {
                bad = 1;
                break;
            }
        }
        if (bad) continue;

        ctx->used[id] = 1;
        ctx->perm[depth] = id;
        ctx->vx[depth + 1] = nx;
        ctx->vy[depth + 1] = ny;
        dfs_mask(ctx, depth + 1, next_rank);
        ctx->used[id] = 0;
    }
}

int64_t exact_simple_mask(int n, const int64_t *sx, const int64_t *sy, uint8_t *out_bits) {
    MaskCtx ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.n = n;
    ctx.sx = sx;
    ctx.sy = sy;
    ctx.bits = out_bits;
    ctx.fact[0] = 1;
    for (int k = 1; k <= n; k++) ctx.fact[k] = ctx.fact[k - 1] * k;
    memset(out_bits, 0, (size_t)ctx.fact[n - 1]);
    ctx.used[0] = 1;
    ctx.perm[0] = 0;
    ctx.vx[0] = 0; ctx.vy[0] = 0;
    ctx.vx[1] = sx[0]; ctx.vy[1] = sy[0];
    dfs_mask(&ctx, 1, 0);
    return ctx.count;
}
