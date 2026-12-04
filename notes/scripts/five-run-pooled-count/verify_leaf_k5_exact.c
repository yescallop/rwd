#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <inttypes.h>
#include <string.h>
#include <time.h>
#include "k5_data.h"

// 100% EXACT INTEGER ARITHMETIC (ZERO FLOATING POINT!)
// Tests k=5 WORDS_1575 (dbl + noAB <= 105) on a cone of rays W[0..nV-1] in Z_{>=0}^7.
// Uses:
//   - Exact Z_5 symmetry on B: b_0 >= b_1, b_2, b_3, b_4 (U[0] subset U[1..4])
//   - Exact 28 C-sums for B, 35 C-sums for A
//   - Exact 9 x uint64_t (576 >= 525) bitmask evaluation for B_PROG5
//   - Exact bitwise-AND BGroup envelope upper bound!

#define MAX_V 64
#define MAX_U 512

static int nV;
static int64_t W[MAX_V][7];
static int64_t S[MAX_V];
static int64_t CV[MAX_V][35];
static int ltA[35][35], ltB[28][28];

static uint64_t upsetsA[MAX_U];
static int nUA;
static int moA_len[MAX_U], moA[MAX_U][35], miA_len[MAX_U], miA[MAX_U][35];

static uint32_t upsetsB[MAX_U];
static int nUB;
static int moB_len[MAX_U], moB[MAX_U][28], miB_len[MAX_U], miB[MAX_U][28];

static uint64_t upA[35], dnA[35];
static uint32_t upB[28], dnB[28];

static void dfsA(int idx, uint64_t ci, uint64_t co) {
    if (idx == 35) {
        if (nUA == MAX_U) exit(EXIT_FAILURE);
        upsetsA[nUA++] = ci;
        return;
    }
    uint64_t bit = 1ULL << idx;
    if ((ci & bit) || (co & bit)) { dfsA(idx + 1, ci, co); return; }
    if ((upA[idx] & co) == 0) dfsA(idx + 1, ci | upA[idx], co);
    if ((dnA[idx] & ci) == 0) dfsA(idx + 1, ci, co | dnA[idx]);
}

static void dfsB(int idx, uint32_t ci, uint32_t co) {
    if (idx == 28) {
        if (nUB == MAX_U) exit(EXIT_FAILURE);
        upsetsB[nUB++] = ci;
        return;
    }
    uint32_t bit = 1u << idx;
    if ((ci & bit) || (co & bit)) { dfsB(idx + 1, ci, co); return; }
    if ((upB[idx] & co) == 0) dfsB(idx + 1, ci | upB[idx], co);
    if ((dnB[idx] & ci) == 0) dfsB(idx + 1, ci, co | dnB[idx]);
}

static inline int chk_sum_lt_1_3A(int u0, int u1, int u2) {
    int l0 = moA_len[u0], l1 = moA_len[u1], l2 = moA_len[u2];
    int n0 = l0 ? l0 : 1, n1 = l1 ? l1 : 1, n2 = l2 ? l2 : 1;
    for (int i0 = 0; i0 < n0; i0++) {
        int a0 = l0 ? moA[u0][i0] : -1;
        for (int i1 = 0; i1 < n1; i1++) {
            int a1 = l1 ? moA[u1][i1] : -1;
            for (int i2 = 0; i2 < n2; i2++) {
                int a2 = l2 ? moA[u2][i2] : -1;
                int ok = 0;
                for (int r = 0; r < nV; r++) {
                    int64_t s = (a0 >= 0 ? CV[r][a0] : 0) + (a1 >= 0 ? CV[r][a1] : 0) + (a2 >= 0 ? CV[r][a2] : 0);
                    if (s < S[r]) { ok = 1; break; }
                }
                if (!ok) return 0;
            }
        }
    }
    return 1;
}

static inline int chk_sum_gt_1_3A(int u0, int u1, int u2) {
    int l0 = miA_len[u0], l1 = miA_len[u1], l2 = miA_len[u2];
    int n0 = l0 ? l0 : 1, n1 = l1 ? l1 : 1, n2 = l2 ? l2 : 1;
    for (int i0 = 0; i0 < n0; i0++) {
        int b0 = l0 ? miA[u0][i0] : -1;
        for (int i1 = 0; i1 < n1; i1++) {
            int b1 = l1 ? miA[u1][i1] : -1;
            for (int i2 = 0; i2 < n2; i2++) {
                int b2 = l2 ? miA[u2][i2] : -1;
                int ok = 0;
                for (int r = 0; r < nV; r++) {
                    int64_t s = (b0 >= 0 ? CV[r][b0] : S[r]) + (b1 >= 0 ? CV[r][b1] : S[r]) + (b2 >= 0 ? CV[r][b2] : S[r]);
                    if (s > S[r]) { ok = 1; break; }
                }
                if (!ok) return 0;
            }
        }
    }
    return 1;
}

static inline int chk_sum_lt_1_3B(int u0, int u1, int u2) {
    int l0 = moB_len[u0], l1 = moB_len[u1], l2 = moB_len[u2];
    int n0 = l0 ? l0 : 1, n1 = l1 ? l1 : 1, n2 = l2 ? l2 : 1;
    for (int i0 = 0; i0 < n0; i0++) {
        int a0 = l0 ? moB[u0][i0] : -1;
        for (int i1 = 0; i1 < n1; i1++) {
            int a1 = l1 ? moB[u1][i1] : -1;
            for (int i2 = 0; i2 < n2; i2++) {
                int a2 = l2 ? moB[u2][i2] : -1;
                int ok = 0;
                for (int r = 0; r < nV; r++) {
                    int64_t s = (a0 >= 0 ? CV[r][a0] : 0) + (a1 >= 0 ? CV[r][a1] : 0) + (a2 >= 0 ? CV[r][a2] : 0);
                    if (s < S[r]) { ok = 1; break; }
                }
                if (!ok) return 0;
            }
        }
    }
    return 1;
}

static inline int chk_sum_gt_1_3B(int u0, int u1, int u2) {
    int l0 = miB_len[u0], l1 = miB_len[u1], l2 = miB_len[u2];
    int n0 = l0 ? l0 : 1, n1 = l1 ? l1 : 1, n2 = l2 ? l2 : 1;
    for (int i0 = 0; i0 < n0; i0++) {
        int b0 = l0 ? miB[u0][i0] : -1;
        for (int i1 = 0; i1 < n1; i1++) {
            int b1 = l1 ? miB[u1][i1] : -1;
            for (int i2 = 0; i2 < n2; i2++) {
                int b2 = l2 ? miB[u2][i2] : -1;
                int ok = 0;
                for (int r = 0; r < nV; r++) {
                    int64_t s = (b0 >= 0 ? CV[r][b0] : S[r]) + (b1 >= 0 ? CV[r][b1] : S[r]) + (b2 >= 0 ? CV[r][b2] : S[r]);
                    if (s > S[r]) { ok = 1; break; }
                }
                if (!ok) return 0;
            }
        }
    }
    return 1;
}

static inline int chk_pair_B(int u0, int u1, int us) {
    if ((upsetsB[us] & ~(upsetsB[u0] & upsetsB[u1])) != 0) return 0;
    int l0 = moB_len[u0], l1 = moB_len[u1], ls = miB_len[us];
    if (ls > 0) {
        int n0 = l0 ? l0 : 1, n1 = l1 ? l1 : 1;
        for (int i0 = 0; i0 < n0; i0++) {
            int a0 = l0 ? moB[u0][i0] : -1;
            for (int i1 = 0; i1 < n1; i1++) {
                int a1 = l1 ? moB[u1][i1] : -1;
                for (int is = 0; is < ls; is++) {
                    int bs = miB[us][is], ok = 0;
                    for (int r = 0; r < nV; r++)
                        if ((a0 >= 0 ? CV[r][a0] : 0) + (a1 >= 0 ? CV[r][a1] : 0) < CV[r][bs]) { ok = 1; break; }
                    if (!ok) return 0;
                }
            }
        }
    }
    int h0 = miB_len[u0], h1 = miB_len[u1], lso = moB_len[us];
    if (lso > 0) {
        int n0 = h0 ? h0 : 1, n1 = h1 ? h1 : 1;
        for (int i0 = 0; i0 < n0; i0++) {
            int b0 = h0 ? miB[u0][i0] : -1;
            for (int i1 = 0; i1 < n1; i1++) {
                int b1 = h1 ? miB[u1][i1] : -1;
                for (int is = 0; is < lso; is++) {
                    int as = moB[us][is], ok = 0;
                    for (int r = 0; r < nV; r++)
                        if ((b0 >= 0 ? CV[r][b0] : S[r]) + (b1 >= 0 ? CV[r][b1] : S[r]) > CV[r][as]) { ok = 1; break; }
                    if (!ok) return 0;
                }
            }
        }
    }
    return 1;
}

static inline int eval_opA(Op op, const uint64_t *U) {
    if (op.kind == 0) return op.xi;
    int is_lt = (int)((U[op.xi] >> op.ci) & 1ULL);
    return is_lt == op.want_lt;
}

// Bitmasks for B_PROG5 (525 entries -> 9 uint64_t words)
static uint64_t ok_mask[10][MAX_U][9];
static uint64_t bit_mask[8][10][MAX_U][9];
static uint64_t ok_const[9];
static uint64_t bit_const[8][9];

#define HTA_SIZE (1 << 16)
#define HTA_MASK (HTA_SIZE - 1)
#define HTG_SIZE (1 << 20)
#define HTG_MASK (HTG_SIZE - 1)

typedef struct {
    uint8_t wA[105 * 256]; // 26,880 bytes!
    uint8_t dA[112];
    int u_rep[3];
    uint64_t hash;
} AProf5;

typedef struct {
    uint64_t ok_w[9];
    uint64_t env_b[8][9];
    uint8_t dB[112];
    uint32_t env_idx[105];
    uint64_t hash;
} BGroup5;

static AProf5 *a_profs;
static int nA = 0, capA = 8192;
static int *htA;

static BGroup5 *b_groups;
static int nBG = 0, capBG = 262144;
static int *htBG;

static uint64_t fnv1a(const void *data, size_t len) {
    const uint8_t *p = (const uint8_t *)data;
    uint64_t h = 14695981039346656037ULL;
    for (size_t i = 0; i < len; i++) { h ^= p[i]; h *= 1099511628211ULL; }
    return h;
}

static void add_a_prof(int u0, int u1, int u2) {
    uint64_t U[3] = {upsetsA[u0], upsetsA[u1], upsetsA[u2]};
    static uint8_t wA[105 * 256];
    uint8_t dA[112];
    memset(wA, 0, sizeof(wA));
    memset(dA, 0, sizeof(dA));
    int tot = 0, max_d = 0;
    for (int p = 0; p < 105; p++) {
        int dp = 0;
        for (int ra = 0; ra < 3; ra++) {
            const AProgEntry5 *e = &A_PROG5[p][ra];
            if (eval_opA(e->ok[0], U) && eval_opA(e->ok[1], U)) {
                if (tot >= 105) return;
                tot++; dp++;
                int m = 0;
                for (int bi = 0; bi < 8; bi++)
                    if (eval_opA(e->b1[bi], U) && eval_opA(e->b2[bi], U)) m |= (1 << bi);
                uint8_t *row = &wA[p * 256];
                for (int mv = 0; mv < 256; mv++)
                    if ((mv & m) == 0) row[mv]++;
            }
        }
        dA[p] = (uint8_t)dp;
        if (dp > max_d) max_d = dp;
    }
    if (tot != 105 || max_d <= 1) return;
    uint64_t h = fnv1a(wA, sizeof(wA));
    uint32_t slot = (uint32_t)(h & HTA_MASK);
    while (htA[slot] != -1) {
        int id = htA[slot];
        if (a_profs[id].hash == h && memcmp(a_profs[id].wA, wA, sizeof(wA)) == 0) return;
        slot = (slot + 1) & HTA_MASK;
    }
    if (nA >= capA) { capA *= 2; a_profs = realloc(a_profs, capA * sizeof(AProf5)); }
    htA[slot] = nA;
    memcpy(a_profs[nA].wA, wA, sizeof(wA));
    memcpy(a_profs[nA].dA, dA, sizeof(dA));
    a_profs[nA].u_rep[0] = u0; a_profs[nA].u_rep[1] = u1; a_profs[nA].u_rep[2] = u2;
    a_profs[nA].hash = h;
    nA++;
}

static long long b_tot105 = 0;

static inline void add_b_group5(const int u[10], const uint64_t m[9]) {
    b_tot105++;
    // Check if Dominant-B (every pattern p=0..104 has exactly 1 bit set in m)
    int is_dom = 1;
    for (int p = 0; p < 105; p++) {
        int id = p * 5;
        int w = id >> 6, b = id & 63;
        uint64_t bits;
        if (b <= 59) bits = (m[w] >> b) & 31ULL;
        else bits = ((m[w] >> b) | (m[w+1] << (64 - b))) & 31ULL;
        if (bits == 0) { is_dom = 0; break; }
    }
    if (is_dom) return;

    uint64_t h = fnv1a(m, 9 * sizeof(uint64_t));
    uint32_t slot = (uint32_t)(h & HTG_MASK);
    while (htBG[slot] != -1) {
        int id = htBG[slot];
        if (b_groups[id].hash == h && memcmp(b_groups[id].ok_w, m, 9 * sizeof(uint64_t)) == 0) {
            for (int bi = 0; bi < 8; bi++)
                for (int w = 0; w < 9; w++) {
                    uint64_t bv = bit_const[bi][w];
                    for (int k = 0; k < 10; k++) bv &= bit_mask[bi][k][u[k]][w];
                    b_groups[id].env_b[bi][w] &= bv;
                }
            return;
        }
        slot = (slot + 1) & HTG_MASK;
    }
    if (nBG >= capBG) { capBG *= 2; b_groups = realloc(b_groups, capBG * sizeof(BGroup5)); }
    htBG[slot] = nBG;
    memcpy(b_groups[nBG].ok_w, m, 9 * sizeof(uint64_t));
    for (int bi = 0; bi < 8; bi++)
        for (int w = 0; w < 9; w++) {
            uint64_t bv = bit_const[bi][w];
            for (int k = 0; k < 10; k++) bv &= bit_mask[bi][k][u[k]][w];
            b_groups[nBG].env_b[bi][w] = bv;
        }
    b_groups[nBG].hash = h;
    nBG++;
}

int main(void) {
    if (scanf("%d", &nV) != 1 || nV < 1 || nV > MAX_V) return 1;
    for (int r = 0; r < nV; r++) {
        int64_t sr = 0;
        for (int k = 0; k < 7; k++) {
            int64_t *coord = &W[r][k];
            if (scanf("%" SCNd64, coord) != 1 || *coord < 0 || *coord > INT64_MAX / 21)
                return 1;
            sr += *coord;
        }
        if (sr == 0) return 1;
        S[r] = sr;
        for (int s = 0; s < 35; s++) {
            int64_t val = 0;
            for (int k = 0; k < 7; k++) val += C_MAT35[s][k] * W[r][k];
            CV[r][s] = val;
        }
    }
    clock_t t0 = clock();
    // Build ltA (35) and ltB (28)
    memset(ltA, 0, sizeof(ltA)); memset(ltB, 0, sizeof(ltB));
    for (int i = 0; i < 35; i++)
        for (int j = 0; j < 35; j++) {
            if (i == j) continue;
            int ge = 1, gt = 0;
            for (int r = 0; r < nV; r++) {
                int64_t d = CV[r][j] - CV[r][i];
                if (d < 0) { ge = 0; break; }
                if (d > 0) gt = 1;
            }
            if (ge && gt) { ltA[i][j] = 1; if (i < 28 && j < 28) ltB[i][j] = 1; }
        }
    for (int i = 0; i < 35; i++) {
        uint64_t um = 1ULL << i, dm = 1ULL << i;
        for (int j = 0; j < 35; j++) { if (ltA[i][j]) um |= (1ULL << j); if (ltA[j][i]) dm |= (1ULL << j); }
        upA[i] = um; dnA[i] = dm;
    }
    for (int i = 0; i < 28; i++) {
        uint32_t um = 1u << i, dm = 1u << i;
        for (int j = 0; j < 28; j++) { if (ltB[i][j]) um |= (1u << j); if (ltB[j][i]) dm |= (1u << j); }
        upB[i] = um; dnB[i] = dm;
    }
    nUA = 0; dfsA(0, 0, 0);
    nUB = 0; dfsB(0, 0, 0);

    // Filter single upsets A & B
    int na = 0;
    for (int u = 0; u < nUA; u++) {
        uint64_t U = upsetsA[u];
        int mo[35], mi[35], lm = 0, li = 0;
        for (int i = 0; i < 35; i++) {
            if ((U >> i) & 1ULL) {
                int is_m = 1; for (int j = 0; j < 35; j++) if (((U >> j) & 1ULL) && ltA[j][i]) { is_m = 0; break; }
                if (is_m) mi[li++] = i;
            } else {
                int is_m = 1; for (int j = 0; j < 35; j++) if (!((U >> j) & 1ULL) && ltA[i][j]) { is_m = 0; break; }
                if (is_m) mo[lm++] = i;
            }
        }
        int ok = 1;
        for (int ia = 0; ia < lm && ok; ia++)
            for (int ib = 0; ib < li && ok; ib++) {
                int g = 0; for (int r = 0; r < nV; r++) if (CV[r][mo[ia]] < CV[r][mi[ib]]) { g = 1; break; }
                if (!g) ok = 0;
            }
        if (ok) { upsetsA[na] = U; moA_len[na] = lm; memcpy(moA[na], mo, lm*sizeof(int)); miA_len[na] = li; memcpy(miA[na], mi, li*sizeof(int)); na++; }
    }
    nUA = na;

    int nb = 0;
    for (int u = 0; u < nUB; u++) {
        uint32_t U = upsetsB[u];
        int mo[28], mi[28], lm = 0, li = 0;
        for (int i = 0; i < 28; i++) {
            if ((U >> i) & 1u) {
                int is_m = 1; for (int j = 0; j < 28; j++) if (((U >> j) & 1u) && ltB[j][i]) { is_m = 0; break; }
                if (is_m) mi[li++] = i;
            } else {
                int is_m = 1; for (int j = 0; j < 28; j++) if (!((U >> j) & 1u) && ltB[i][j]) { is_m = 0; break; }
                if (is_m) mo[lm++] = i;
            }
        }
        int ok = 1;
        for (int ia = 0; ia < lm && ok; ia++)
            for (int ib = 0; ib < li && ok; ib++) {
                int g = 0; for (int r = 0; r < nV; r++) if (CV[r][mo[ia]] < CV[r][mi[ib]]) { g = 1; break; }
                if (!g) ok = 0;
            }
        if (ok) { upsetsB[nb] = U; moB_len[nb] = lm; memcpy(moB[nb], mo, lm*sizeof(int)); miB_len[nb] = li; memcpy(miB[nb], mi, li*sizeof(int)); nb++; }
    }
    nUB = nb;

    // Precompute ok_mask and bit_mask for B_PROG5
    memset(ok_const, 0, sizeof(ok_const)); memset(bit_const, 0, sizeof(bit_const));
    for (int p = 0; p < 105; p++)
        for (int rb = 0; rb < 5; rb++) {
            int id = p * 5 + rb, w = id >> 6, b = id & 63;
            const BProgEntry5 *e = &B_PROG5[p][rb];
            int okc = 1;
            for (int t = 0; t < 4; t++) if (e->ok[t].kind == 0 && !e->ok[t].xi) okc = 0;
            if (okc) ok_const[w] |= (1ULL << b);
            for (int bi = 0; bi < 8; bi++) {
                int bc = 1;
                if (e->b1[bi].kind == 0 && !e->b1[bi].xi) bc = 0;
                if (e->b2[bi].kind == 0 && !e->b2[bi].xi) bc = 0;
                if (bc) bit_const[bi][w] |= (1ULL << b);
            }
        }
    for (int k = 0; k < 10; k++)
        for (int u = 0; u < nUB; u++) {
            uint32_t U = upsetsB[u];
            for (int w = 0; w < 9; w++) {
                ok_mask[k][u][w] = ok_const[w];
                for (int bi = 0; bi < 8; bi++) bit_mask[bi][k][u][w] = bit_const[bi][w];
            }
            for (int p = 0; p < 105; p++)
                for (int rb = 0; rb < 5; rb++) {
                    int id = p * 5 + rb, w = id >> 6, b = id & 63;
                    const BProgEntry5 *e = &B_PROG5[p][rb];
                    for (int t = 0; t < 4; t++)
                        if (e->ok[t].kind == 1 && e->ok[t].xi == k && (((U >> e->ok[t].ci) & 1u) != (uint32_t)e->ok[t].want_lt))
                            ok_mask[k][u][w] &= ~(1ULL << b);
                    for (int bi = 0; bi < 8; bi++) {
                        Op ops[2] = {e->b1[bi], e->b2[bi]};
                        for (int t = 0; t < 2; t++)
                            if (ops[t].kind == 1 && ops[t].xi == k && (((U >> ops[t].ci) & 1u) != (uint32_t)ops[t].want_lt))
                                bit_mask[bi][k][u][w] &= ~(1ULL << b);
                    }
                }
        }

    a_profs = malloc(capA * sizeof(AProf5));
    b_groups = malloc(capBG * sizeof(BGroup5));
    htA = malloc(HTA_SIZE * sizeof(int)); memset(htA, -1, HTA_SIZE * sizeof(int));
    htBG = malloc(HTG_SIZE * sizeof(int)); memset(htBG, -1, HTG_SIZE * sizeof(int));

    // Enumerate A triples
    for (int i = 0; i < nUA; i++)
        for (int j = i; j < nUA; j++)
            for (int k = j; k < nUA; k++)
                if (chk_sum_lt_1_3A(i, j, k) && chk_sum_gt_1_3A(i, j, k)) {
                    int p[6][3] = {{i,j,k},{i,k,j},{j,i,k},{j,k,i},{k,i,j},{k,j,i}};
                    for (int t = 0; t < 6; t++) {
                        int dup = 0;
                        for (int s = 0; s < t; s++)
                            if (p[t][0]==p[s][0] && p[t][1]==p[s][1] && p[t][2]==p[s][2]) { dup=1; break; }
                        if (!dup) add_a_prof(p[t][0], p[t][1], p[t][2]);
                    }
                }
    fprintf(stderr, "nUA=%d, nUB=%d, nA=%d (%.2fs)\n", nUA, nUB, nA, (double)(clock()-t0)/CLOCKS_PER_SEC);

    // Precompute B pair sums and 3-term sums
    int *sc_data = malloc((size_t)nUB * nUB * nUB * sizeof(int));
    int sc_off[MAX_U][MAX_U], sc_len[MAX_U][MAX_U], tot_sc = 0;
    for (int i = 0; i < nUB; i++)
        for (int j = 0; j < nUB; j++) {
            sc_off[i][j] = tot_sc;
            for (int s = 0; s < nUB; s++) if (chk_pair_B(i, j, s)) sc_data[tot_sc++] = s;
            sc_len[i][j] = tot_sc - sc_off[i][j];
        }
    int *rs_i = malloc((size_t)tot_sc * sizeof(int));
    int *rs_j = malloc((size_t)tot_sc * sizeof(int));
    int rs_off[MAX_U], rs_len[MAX_U], tot_rs = 0;
    for (int s = 0; s < nUB; s++) {
        rs_off[s] = tot_rs;
        for (int i = 0; i < nUB; i++)
            for (int j = 0; j < nUB; j++) {
                int off = sc_off[i][j], len = sc_len[i][j];
                for (int k = 0; k < len; k++)
                    if (sc_data[off + k] == s) { rs_i[tot_rs] = i; rs_j[tot_rs] = j; tot_rs++; break; }
            }
        rs_len[s] = tot_rs - rs_off[s];
    }
    int *t_a = malloc((size_t)nUB * nUB * nUB * sizeof(int));
    int *t_b = malloc((size_t)nUB * nUB * nUB * sizeof(int));
    int t_off[MAX_U], t_len[MAX_U], tot_t = 0;
    for (int u = 0; u < nUB; u++) {
        t_off[u] = tot_t;
        for (int v = 0; v < nUB; v++)
            for (int w = 0; w < nUB; w++)
                if (chk_sum_lt_1_3B(u, v, w) && chk_sum_gt_1_3B(u, v, w)) {
                    t_a[tot_t] = v; t_b[tot_t] = w; tot_t++;
                }
        t_len[u] = tot_t - t_off[u];
    }

    // Enumerate B 10-tuples with EXACT Z_5 symmetry: b_0 >= b_1, b_2, b_3, b_4
    // (i.e. upsetsB[u0] is a subset of upsetsB[uj] for j=1..4!)
    long long b10 = 0;
    for (int u01 = 0; u01 < nUB; u01++) {
        int r01_o = rs_off[u01], r01_l = rs_len[u01];
        int to = t_off[u01], tl = t_len[u01];
        for (int k01 = 0; k01 < r01_l; k01++) {
            int u0 = rs_i[r01_o + k01], u1 = rs_j[r01_o + k01];
            uint32_t U0 = upsetsB[u0];
            if ((U0 & ~upsetsB[u1]) != 0) continue; // Z_5 symmetry: b0 >= b1
            uint64_t m01[9];
            for (int w = 0; w < 9; w++) m01[w] = ok_mask[0][u0][w] & ok_mask[1][u1][w] & ok_mask[5][u01][w];
            for (int kt = 0; kt < tl; kt++) {
                int u23 = t_a[to + kt], u4 = t_b[to + kt];
                if ((U0 & ~upsetsB[u4]) != 0) continue; // b0 >= b4
                int o40 = sc_off[u4][u0], l40 = sc_len[u4][u0];
                if (l40 == 0) continue;
                uint64_t m01_23_4[9];
                int pc1 = 0;
                for (int w = 0; w < 9; w++) {
                    m01_23_4[w] = m01[w] & ok_mask[7][u23][w] & ok_mask[4][u4][w];
                    pc1 += __builtin_popcountll(m01_23_4[w]);
                }
                if (pc1 < 105) continue;
                int r23_o = rs_off[u23], r23_l = rs_len[u23];
                for (int k23 = 0; k23 < r23_l; k23++) {
                    int u2 = rs_i[r23_o + k23], u3 = rs_j[r23_o + k23];
                    if ((U0 & ~upsetsB[u2]) != 0 || (U0 & ~upsetsB[u3]) != 0) continue; // b0 >= b2, b3
                    int o12 = sc_off[u1][u2], l12 = sc_len[u1][u2];
                    int o34 = sc_off[u3][u4], l34 = sc_len[u3][u4];
                    if (l12 == 0 || l34 == 0) continue;
                    uint64_t m_base[9];
                    int pc2 = 0;
                    for (int w = 0; w < 9; w++) {
                        m_base[w] = m01_23_4[w] & ok_mask[2][u2][w] & ok_mask[3][u3][w];
                        pc2 += __builtin_popcountll(m_base[w]);
                    }
                    if (pc2 < 105) continue;
                    for (int k40 = 0; k40 < l40; k40++) {
                        int u40 = sc_data[o40 + k40];
                        if (!chk_sum_lt_1_3B(u23, u40, u1) || !chk_sum_gt_1_3B(u23, u40, u1)) continue;
                        uint64_t m_40[9];
                        int pc3 = 0;
                        for (int w = 0; w < 9; w++) {
                            m_40[w] = m_base[w] & ok_mask[9][u40][w];
                            pc3 += __builtin_popcountll(m_40[w]);
                        }
                        if (pc3 < 105) continue;
                        for (int k12 = 0; k12 < l12; k12++) {
                            int u12 = sc_data[o12 + k12];
                            if (!chk_sum_lt_1_3B(u40, u12, u3) || !chk_sum_gt_1_3B(u40, u12, u3)) continue;
                            uint64_t m_12[9];
                            int pc4 = 0;
                            for (int w = 0; w < 9; w++) {
                                m_12[w] = m_40[w] & ok_mask[6][u12][w];
                                pc4 += __builtin_popcountll(m_12[w]);
                            }
                            if (pc4 < 105) continue;
                            for (int k34 = 0; k34 < l34; k34++) {
                                int u34 = sc_data[o34 + k34];
                                if (!chk_sum_lt_1_3B(u12, u34, u0) || !chk_sum_gt_1_3B(u12, u34, u0)) continue;
                                if (!chk_sum_lt_1_3B(u01, u34, u2) || !chk_sum_gt_1_3B(u01, u34, u2)) continue;
                                b10++;
                                uint64_t mf[9];
                                int pc5 = 0;
                                for (int w = 0; w < 9; w++) {
                                    mf[w] = m_12[w] & ok_mask[8][u34][w];
                                    pc5 += __builtin_popcountll(mf[w]);
                                }
                                if (pc5 == 105) {
                                    int uvec[10] = {u0, u1, u2, u3, u4, u01, u12, u23, u34, u40};
                                    add_b_group5(uvec, mf);
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    // Unpack env_idx and dB
    for (int bg = 0; bg < nBG; bg++) {
        memset(b_groups[bg].dB, 0, 112);
        int tot = 0;
        for (int w = 0; w < 9; w++) {
            uint64_t m = b_groups[bg].ok_w[w];
            while (m) {
                int b = __builtin_ctzll(m); m &= m - 1;
                int id = (w << 6) + b;
                int p = id / 5;
                b_groups[bg].dB[p]++;
                int mv = 0;
                for (int bi = 0; bi < 8; bi++)
                    if ((b_groups[bg].env_b[bi][w] >> b) & 1ULL) mv |= (1 << bi);
                b_groups[bg].env_idx[tot++] = (uint32_t)(p * 256 + mv);
            }
        }
    }
    clock_t t1 = clock();
    fprintf(stderr, "B: b10=%lld, tot105=%lld, nBG=%d (enum %.2fs)\n",
            b10, b_tot105, nBG, (double)(t1 - t0) / CLOCKS_PER_SEC);

    // Check max score!
    int best = 105;
    for (int ai = 0; ai < nA && best <= 105; ai++) {
        const uint8_t *wA = a_profs[ai].wA;
        const uint8_t *dA = a_profs[ai].dA;
        for (int bg = 0; bg < nBG; bg++) {
            const uint8_t *dB = b_groups[bg].dB;
            int dbl = 0;
            for (int p = 0; p < 105; p++) dbl += dB[p] * dA[p];
            if (dbl <= 105) continue;
            const uint32_t *eidx = b_groups[bg].env_idx;
            int s = 0;
            for (int t = 0; t < 105; t++) s += wA[eidx[t]];
            if (s > best) { best = s; break; }
        }
    }
    clock_t t2 = clock();
    fprintf(stderr, "Score check: %.2fs, MAX_SCORE=%d\n", (double)(t2 - t1) / CLOCKS_PER_SEC, best);
    printf("MAX_SCORE %d\n", best);
    return 0;
}
