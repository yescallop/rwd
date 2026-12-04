#include <stdio.h>
#include <stdlib.h>
#include <inttypes.h>
#include <string.h>
#include <time.h>
#include "k4_data.h"

// 100% EXACT INTEGER ARITHMETIC (ZERO FLOATING POINT!)
// Ultra-fast bitmask B_PROG evaluation (4 x uint64_t = 256 bits >= 240 entries).

#define MAX_V 128
#define MAX_U 1024

static int nV;
static int64_t W[MAX_V][6];
static int64_t S[MAX_V];
static int64_t CV[MAX_V][24];
static int lt[24][24];

static uint32_t upsets[MAX_U];
static int nU;
static int mo_len[MAX_U], mo_list[MAX_U][24];
static int mi_len[MAX_U], mi_list[MAX_U][24];
static uint32_t up_mask[24], dn_mask[24];

// Precomputed bitmasks for B_PROG (240 entries -> 4 uint64_t words)
// ok_mask[k][u][w]: bit (p*4+rb) is 1 iff all ok-ops of (p,rb) using B-func k are satisfied by upsets[u]
static uint64_t ok_mask[6][MAX_U][4];
// Precomputed bitmasks for each of the 6 bits bi=0..5 of B_PROG:
// bit_mask[bi][k][u][w]: bit (p*4+rb) is 1 iff all ops in (b1[bi], b2[bi]) using B-func k are satisfied by upsets[u]
static uint64_t bit_mask[6][6][MAX_U][4];
// Constant-false masks for ok and bits (in case op.kind==0 && op.xi==0)
static uint64_t ok_const[4];
static uint64_t bit_const[6][4];

static void dfs_upsets(int idx, uint32_t cur_in, uint32_t cur_out) {
    if (idx == 24) {
        if (nU == MAX_U) {
            fprintf(stderr, "Too many up-sets for the leaf checker\n");
            exit(EXIT_FAILURE);
        }
        upsets[nU++] = cur_in;
        return;
    }
    uint32_t bit = 1u << idx;
    if ((cur_in & bit) || (cur_out & bit)) {
        dfs_upsets(idx + 1, cur_in, cur_out);
        return;
    }
    if ((up_mask[idx] & cur_out) == 0)
        dfs_upsets(idx + 1, cur_in | up_mask[idx], cur_out);
    if ((dn_mask[idx] & cur_in) == 0)
        dfs_upsets(idx + 1, cur_in, cur_out | dn_mask[idx]);
}

static inline int check_sum_lt_1_3(int u0, int u1, int u2) {
    int l0 = mo_len[u0], l1 = mo_len[u1], l2 = mo_len[u2];
    int n0 = l0 ? l0 : 1, n1 = l1 ? l1 : 1, n2 = l2 ? l2 : 1;
    for (int i0 = 0; i0 < n0; i0++) {
        int a0 = l0 ? mo_list[u0][i0] : -1;
        for (int i1 = 0; i1 < n1; i1++) {
            int a1 = l1 ? mo_list[u1][i1] : -1;
            for (int i2 = 0; i2 < n2; i2++) {
                int a2 = l2 ? mo_list[u2][i2] : -1;
                int ok = 0;
                for (int r = 0; r < nV; r++) {
                    int64_t s = (a0 >= 0 ? CV[r][a0] : 0)
                              + (a1 >= 0 ? CV[r][a1] : 0)
                              + (a2 >= 0 ? CV[r][a2] : 0);
                    if (s < S[r]) { ok = 1; break; }
                }
                if (!ok) return 0;
            }
        }
    }
    return 1;
}

static inline int check_sum_gt_1_3(int u0, int u1, int u2) {
    int l0 = mi_len[u0], l1 = mi_len[u1], l2 = mi_len[u2];
    int n0 = l0 ? l0 : 1, n1 = l1 ? l1 : 1, n2 = l2 ? l2 : 1;
    for (int i0 = 0; i0 < n0; i0++) {
        int b0 = l0 ? mi_list[u0][i0] : -1;
        for (int i1 = 0; i1 < n1; i1++) {
            int b1 = l1 ? mi_list[u1][i1] : -1;
            for (int i2 = 0; i2 < n2; i2++) {
                int b2 = l2 ? mi_list[u2][i2] : -1;
                int ok = 0;
                for (int r = 0; r < nV; r++) {
                    int64_t s = (b0 >= 0 ? CV[r][b0] : S[r])
                              + (b1 >= 0 ? CV[r][b1] : S[r])
                              + (b2 >= 0 ? CV[r][b2] : S[r]);
                    if (s > S[r]) { ok = 1; break; }
                }
                if (!ok) return 0;
            }
        }
    }
    return 1;
}

static inline int check_pair_lt_sum(int u0, int u1, int us) {
    int l0 = mo_len[u0], l1 = mo_len[u1], ls = mi_len[us];
    if (ls == 0) return 1;
    int n0 = l0 ? l0 : 1, n1 = l1 ? l1 : 1;
    for (int i0 = 0; i0 < n0; i0++) {
        int a0 = l0 ? mo_list[u0][i0] : -1;
        for (int i1 = 0; i1 < n1; i1++) {
            int a1 = l1 ? mo_list[u1][i1] : -1;
            for (int is = 0; is < ls; is++) {
                int bs = mi_list[us][is];
                int ok = 0;
                for (int r = 0; r < nV; r++) {
                    int64_t lhs = (a0 >= 0 ? CV[r][a0] : 0) + (a1 >= 0 ? CV[r][a1] : 0);
                    if (lhs < CV[r][bs]) { ok = 1; break; }
                }
                if (!ok) return 0;
            }
        }
    }
    return 1;
}

static inline int check_pair_gt_sum(int u0, int u1, int us) {
    int l0 = mi_len[u0], l1 = mi_len[u1], ls = mo_len[us];
    if (ls == 0) return 1;
    int n0 = l0 ? l0 : 1, n1 = l1 ? l1 : 1;
    for (int i0 = 0; i0 < n0; i0++) {
        int b0 = l0 ? mi_list[u0][i0] : -1;
        for (int i1 = 0; i1 < n1; i1++) {
            int b1 = l1 ? mi_list[u1][i1] : -1;
            for (int is = 0; is < ls; is++) {
                int as = mo_list[us][is];
                int ok = 0;
                for (int r = 0; r < nV; r++) {
                    int64_t lhs = (b0 >= 0 ? CV[r][b0] : S[r]) + (b1 >= 0 ? CV[r][b1] : S[r]);
                    if (lhs > CV[r][as]) { ok = 1; break; }
                }
                if (!ok) return 0;
            }
        }
    }
    return 1;
}

static inline int check_b_quad(int u0, int u2, int u01, int u03) {
    int l01 = mo_len[u01], l03 = mo_len[u03], l2 = mo_len[u2], h0 = mi_len[u0];
    int n01 = l01 ? l01 : 1, n03 = l03 ? l03 : 1, n2 = l2 ? l2 : 1, nh0 = h0 ? h0 : 1;
    for (int i01 = 0; i01 < n01; i01++) {
        int a01 = l01 ? mo_list[u01][i01] : -1;
        for (int i03 = 0; i03 < n03; i03++) {
            int a03 = l03 ? mo_list[u03][i03] : -1;
            for (int i2 = 0; i2 < n2; i2++) {
                int a2 = l2 ? mo_list[u2][i2] : -1;
                for (int i0 = 0; i0 < nh0; i0++) {
                    int b0 = h0 ? mi_list[u0][i0] : -1;
                    int ok = 0;
                    for (int r = 0; r < nV; r++) {
                        int64_t val = (a01 >= 0 ? CV[r][a01] : 0)
                                    + (a03 >= 0 ? CV[r][a03] : 0)
                                    + (a2 >= 0 ? CV[r][a2] : 0)
                                    - (b0 >= 0 ? CV[r][b0] : S[r]);
                        if (val < S[r]) { ok = 1; break; }
                    }
                    if (!ok) return 0;
                }
            }
        }
    }
    int h01 = mi_len[u01], h03 = mi_len[u03], h2 = mi_len[u2], l0 = mo_len[u0];
    int nh01 = h01 ? h01 : 1, nh03 = h03 ? h03 : 1, nh2 = h2 ? h2 : 1, nl0 = l0 ? l0 : 1;
    for (int i01 = 0; i01 < nh01; i01++) {
        int b01 = h01 ? mi_list[u01][i01] : -1;
        for (int i03 = 0; i03 < nh03; i03++) {
            int b03 = h03 ? mi_list[u03][i03] : -1;
            for (int i2 = 0; i2 < nh2; i2++) {
                int b2 = h2 ? mi_list[u2][i2] : -1;
                for (int i0 = 0; i0 < nl0; i0++) {
                    int a0 = l0 ? mo_list[u0][i0] : -1;
                    int ok = 0;
                    for (int r = 0; r < nV; r++) {
                        int64_t val = (b01 >= 0 ? CV[r][b01] : S[r])
                                    + (b03 >= 0 ? CV[r][b03] : S[r])
                                    + (b2 >= 0 ? CV[r][b2] : S[r])
                                    - (a0 >= 0 ? CV[r][a0] : 0);
                        if (val > S[r]) { ok = 1; break; }
                    }
                    if (!ok) return 0;
                }
            }
        }
    }
    return 1;
}

static inline int eval_op(Op op, const uint32_t *U) {
    if (op.kind == 0) return op.xi;
    int is_lt = (U[op.xi] >> op.ci) & 1;
    return is_lt == op.want_lt;
}

#define HTA_SIZE (1 << 16)
#define HTA_MASK (HTA_SIZE - 1)
#define HTG_SIZE (1 << 18)
#define HTG_MASK (HTG_SIZE - 1)

typedef struct {
    uint8_t wA[3840];
    uint8_t dA[64];
    int u_rep[3];
    uint64_t hash;
} AProf;

typedef struct {
    uint64_t ok_w[4];     // 240-bit signature of surviving (p, rb)
    uint64_t env_b[6][4]; // bitwise AND of each of the 6 mask bits across the group!
    uint8_t dB[64];
    uint16_t env_idx[60]; // populated after enumeration from ok_w & env_b
    int u_rep[6];
    uint64_t hash;
} BGroup;

static AProf *a_profs;
static int nA = 0, capA = 16384;
static int *htA;

static BGroup *b_groups;
static int nBG = 0, capBG = 131072;
static int *htBG;

static uint64_t fnv1a(const void *data, size_t len) {
    const uint8_t *p = (const uint8_t *)data;
    uint64_t h = 14695981039346656037ULL;
    for (size_t i = 0; i < len; i++) {
        h ^= p[i];
        h *= 1099511628211ULL;
    }
    return h;
}

static inline uint64_t hash4(uint64_t a, uint64_t b, uint64_t c, uint64_t d) {
    uint64_t h = a * 0x9e3779b97f4a7c15ULL;
    h ^= b * 0xbf58476d1ce4e5b9ULL;
    h ^= c * 0x94d049bb133111ebULL;
    h ^= d * 0x517cc1b727220a95ULL;
    h ^= h >> 30;
    return h;
}

// Check if all 60 4-bit nibbles of (m0, m1, m2, m3) have popcount == 1 (Dominant-B)
static inline int is_dom_b(uint64_t m0, uint64_t m1, uint64_t m2, uint64_t m3) {
    // A 4-bit nibble has >1 bit set iff x & (x - 1) doesn't clear it? Easier: check nibble by nibble?
    // Even faster SWAR: for each 4-bit nibble, check if it's in {1, 2, 4, 8} (since tot==60, all 60 nibbles == 1 iff none is 0!)
    // Since total popcount is 60 across 60 nibbles, max_d <= 1 iff EVERY nibble is nonzero!
    // Check if any nibble in a 64-bit word (16 nibbles) is zero:
    // (m | (m>>1) | (m>>2) | (m>>3)) & 0x1111111111111111ULL == 0x1111111111111111ULL!
    const uint64_t mask16 = 0x1111111111111111ULL;
    const uint64_t mask12 = 0x0000111111111111ULL; // last 12 nibbles (48 bits) in m3
    uint64_t r0 = (m0 | (m0 >> 1) | (m0 >> 2) | (m0 >> 3)) & mask16;
    if (r0 != mask16) return 0;
    uint64_t r1 = (m1 | (m1 >> 1) | (m1 >> 2) | (m1 >> 3)) & mask16;
    if (r1 != mask16) return 0;
    uint64_t r2 = (m2 | (m2 >> 1) | (m2 >> 2) | (m2 >> 3)) & mask16;
    if (r2 != mask16) return 0;
    uint64_t r3 = (m3 | (m3 >> 1) | (m3 >> 2) | (m3 >> 3)) & mask12;
    return (r3 == mask12);
}

static void add_a_prof(int u0, int u1, int u2) {
    uint32_t U[3] = {upsets[u0], upsets[u1], upsets[u2]};
    uint8_t wA[3840], dA[64];
    memset(wA, 0, sizeof(wA));
    memset(dA, 0, sizeof(dA));
    int tot = 0, max_d = 0;
    for (int p = 0; p < 60; p++) {
        int dp = 0;
        for (int ra = 0; ra < 3; ra++) {
            const AProgEntry *e = &A_PROG[p][ra];
            if (eval_op(e->ok[0], U) && eval_op(e->ok[1], U)) {
                if (tot >= 60) return;
                tot++; dp++;
                int m = 0;
                for (int bi = 0; bi < 6; bi++)
                    if (eval_op(e->b1[bi], U) && eval_op(e->b2[bi], U)) m |= (1 << bi);
                uint8_t *row = &wA[p * 64];
                for (int mv = 0; mv < 64; mv++)
                    if ((mv & m) == 0) row[mv]++;
            }
        }
        dA[p] = (uint8_t)dp;
        if (dp > max_d) max_d = dp;
    }
    if (tot != 60 || max_d <= 1) return;
    uint64_t h = fnv1a(wA, sizeof(wA));
    uint32_t slot = (uint32_t)(h & HTA_MASK);
    while (htA[slot] != -1) {
        int id = htA[slot];
        if (a_profs[id].hash == h && memcmp(a_profs[id].wA, wA, sizeof(wA)) == 0) return;
        slot = (slot + 1) & HTA_MASK;
    }
    if (nA >= capA) { capA *= 2; a_profs = realloc(a_profs, capA * sizeof(AProf)); }
    htA[slot] = nA;
    memcpy(a_profs[nA].wA, wA, sizeof(wA));
    memcpy(a_profs[nA].dA, dA, sizeof(dA));
    a_profs[nA].u_rep[0] = u0; a_profs[nA].u_rep[1] = u1; a_profs[nA].u_rep[2] = u2;
    a_profs[nA].hash = h;
    nA++;
}

static inline void add_b_group_fast(int u0, int u1, int u2, int u3, int u01, int u03,
                                    const uint64_t ok_0123[4]) {
    uint64_t m0 = ok_0123[0] & ok_mask[5][u03][0];
    uint64_t m1 = ok_0123[1] & ok_mask[5][u03][1];
    uint64_t m2 = ok_0123[2] & ok_mask[5][u03][2];
    uint64_t m3 = ok_0123[3] & ok_mask[5][u03][3];
    int tot = __builtin_popcountll(m0) + __builtin_popcountll(m1)
            + __builtin_popcountll(m2) + __builtin_popcountll(m3);
    if (tot != 60) return;
    if (is_dom_b(m0, m1, m2, m3)) return;

    uint64_t h = hash4(m0, m1, m2, m3);
    uint32_t slot = (uint32_t)(h & HTG_MASK);
    while (htBG[slot] != -1) {
        int id = htBG[slot];
        if (b_groups[id].ok_w[0] == m0 && b_groups[id].ok_w[1] == m1 &&
            b_groups[id].ok_w[2] == m2 && b_groups[id].ok_w[3] == m3) {
            // Update bitwise-AND of all 6 mask bits in 24 uint64 ANDs!
            for (int bi = 0; bi < 6; bi++) {
                for (int w = 0; w < 4; w++) {
                    uint64_t bval = bit_const[bi][w]
                        & bit_mask[bi][0][u0][w] & bit_mask[bi][1][u1][w]
                        & bit_mask[bi][2][u2][w] & bit_mask[bi][3][u3][w]
                        & bit_mask[bi][4][u01][w] & bit_mask[bi][5][u03][w];
                    b_groups[id].env_b[bi][w] &= bval;
                }
            }
            return;
        }
        slot = (slot + 1) & HTG_MASK;
    }
    if (nBG >= capBG) { capBG *= 2; b_groups = realloc(b_groups, capBG * sizeof(BGroup)); }
    htBG[slot] = nBG;
    b_groups[nBG].ok_w[0] = m0; b_groups[nBG].ok_w[1] = m1;
    b_groups[nBG].ok_w[2] = m2; b_groups[nBG].ok_w[3] = m3;
    for (int bi = 0; bi < 6; bi++) {
        for (int w = 0; w < 4; w++) {
            b_groups[nBG].env_b[bi][w] = bit_const[bi][w]
                & bit_mask[bi][0][u0][w] & bit_mask[bi][1][u1][w]
                & bit_mask[bi][2][u2][w] & bit_mask[bi][3][u3][w]
                & bit_mask[bi][4][u01][w] & bit_mask[bi][5][u03][w];
        }
    }
    b_groups[nBG].u_rep[0] = u0; b_groups[nBG].u_rep[1] = u1; b_groups[nBG].u_rep[2] = u2;
    b_groups[nBG].u_rep[3] = u3; b_groups[nBG].u_rep[4] = u01; b_groups[nBG].u_rep[5] = u03;
    b_groups[nBG].hash = h;
    nBG++;
}

static int *sum_cands_data;
static int sum_cands_off[MAX_U][MAX_U];
static int sum_cands_len[MAX_U][MAX_U];

int main(void) {
    if (scanf("%d", &nV) != 1 || nV < 1 || nV > MAX_V) return 1;
    for (int r = 0; r < nV; r++) {
        int64_t sr = 0;
        for (int k = 0; k < 6; k++) {
            if (scanf("%" SCNd64, &W[r][k]) != 1 || W[r][k] < 0 || W[r][k] >= (INT64_C(1) << 50)) return 1;
            sr += W[r][k];
        }
        S[r] = sr;
        for (int s = 0; s < 24; s++) {
            int64_t val = 0;
            for (int k = 0; k < 6; k++) val += C_MAT[s][k] * W[r][k];
            CV[r][s] = val;
        }
    }

    clock_t t0 = clock();
    memset(lt, 0, sizeof(lt));
    for (int i = 0; i < 24; i++) {
        for (int j = 0; j < 24; j++) {
            if (i == j) continue;
            int all_ge = 1, any_gt = 0;
            for (int r = 0; r < nV; r++) {
                int64_t d = CV[r][j] - CV[r][i];
                if (d < 0) { all_ge = 0; break; }
                if (d > 0) any_gt = 1;
            }
            if (all_ge && any_gt) lt[i][j] = 1;
        }
    }
    for (int i = 0; i < 24; i++) {
        uint32_t um = 1u << i, dm = 1u << i;
        for (int j = 0; j < 24; j++) {
            if (lt[i][j]) um |= (1u << j);
            if (lt[j][i]) dm |= (1u << j);
        }
        up_mask[i] = um; dn_mask[i] = dm;
    }
    nU = 0;
    dfs_upsets(0, 0, 0);

    int new_nU = 0;
    for (int u = 0; u < nU; u++) {
        uint32_t U = upsets[u];
        int mo[24], mi[24], lm = 0, li = 0;
        for (int i = 0; i < 24; i++) {
            if ((U >> i) & 1) {
                int is_min = 1;
                for (int j = 0; j < 24; j++) if (((U >> j) & 1) && lt[j][i]) { is_min = 0; break; }
                if (is_min) mi[li++] = i;
            } else {
                int is_max = 1;
                for (int j = 0; j < 24; j++) if (!((U >> j) & 1) && lt[i][j]) { is_max = 0; break; }
                if (is_max) mo[lm++] = i;
            }
        }
        int ok = 1;
        for (int ia = 0; ia < lm && ok; ia++) {
            for (int ib = 0; ib < li && ok; ib++) {
                int good = 0;
                for (int r = 0; r < nV; r++)
                    if (CV[r][mo[ia]] < CV[r][mi[ib]]) { good = 1; break; }
                if (!good) ok = 0;
            }
        }
        if (ok) {
            upsets[new_nU] = U;
            mo_len[new_nU] = lm; memcpy(mo_list[new_nU], mo, lm * sizeof(int));
            mi_len[new_nU] = li; memcpy(mi_list[new_nU], mi, li * sizeof(int));
            new_nU++;
        }
    }
    nU = new_nU;

    // Precompute ok_mask and bit_mask!
    memset(ok_const, 0, sizeof(ok_const));
    memset(bit_const, 0, sizeof(bit_const));
    for (int p = 0; p < 60; p++) {
        for (int rb = 0; rb < 4; rb++) {
            int id = p * 4 + rb;
            int w = id >> 6, b = id & 63;
            const BProgEntry *e = &B_PROG[p][rb];
            int okc = 1;
            for (int t = 0; t < 3; t++) if (e->ok[t].kind == 0 && !e->ok[t].xi) okc = 0;
            if (okc) ok_const[w] |= (1ULL << b);
            for (int bi = 0; bi < 6; bi++) {
                int bc = 1;
                if (e->b1[bi].kind == 0 && !e->b1[bi].xi) bc = 0;
                if (e->b2[bi].kind == 0 && !e->b2[bi].xi) bc = 0;
                if (bc) bit_const[bi][w] |= (1ULL << b);
            }
        }
    }
    for (int k = 0; k < 6; k++) {
        for (int u = 0; u < nU; u++) {
            uint32_t U = upsets[u];
            for (int w = 0; w < 4; w++) {
                ok_mask[k][u][w] = ok_const[w];
                for (int bi = 0; bi < 6; bi++) bit_mask[bi][k][u][w] = bit_const[bi][w];
            }
            for (int p = 0; p < 60; p++) {
                for (int rb = 0; rb < 4; rb++) {
                    int id = p * 4 + rb;
                    int w = id >> 6, b = id & 63;
                    const BProgEntry *e = &B_PROG[p][rb];
                    for (int t = 0; t < 3; t++) {
                        if (e->ok[t].kind == 1 && e->ok[t].xi == k) {
                            if ((((U >> e->ok[t].ci) & 1) != (uint32_t)e->ok[t].want_lt))
                                ok_mask[k][u][w] &= ~(1ULL << b);
                        }
                    }
                    for (int bi = 0; bi < 6; bi++) {
                        Op ops[2] = {e->b1[bi], e->b2[bi]};
                        for (int t = 0; t < 2; t++) {
                            if (ops[t].kind == 1 && ops[t].xi == k) {
                                if ((((U >> ops[t].ci) & 1) != (uint32_t)ops[t].want_lt))
                                    bit_mask[bi][k][u][w] &= ~(1ULL << b);
                            }
                        }
                    }
                }
            }
        }
    }

    a_profs = malloc(capA * sizeof(AProf));
    b_groups = malloc(capBG * sizeof(BGroup));
    htA = malloc(HTA_SIZE * sizeof(int)); memset(htA, -1, HTA_SIZE * sizeof(int));
    htBG = malloc(HTG_SIZE * sizeof(int)); memset(htBG, -1, HTG_SIZE * sizeof(int));

    for (int i = 0; i < nU; i++)
        for (int j = i; j < nU; j++)
            for (int k = j; k < nU; k++)
                if (check_sum_lt_1_3(i, j, k) && check_sum_gt_1_3(i, j, k)) {
                    int p[6][3] = {{i,j,k},{i,k,j},{j,i,k},{j,k,i},{k,i,j},{k,j,i}};
                    for (int t = 0; t < 6; t++) {
                        int dup = 0;
                        for (int s = 0; s < t; s++)
                            if (p[t][0]==p[s][0] && p[t][1]==p[s][1] && p[t][2]==p[s][2]) { dup=1; break; }
                        if (!dup) add_a_prof(p[t][0], p[t][1], p[t][2]);
                    }
                }

    int total_sc = 0;
    sum_cands_data = malloc((size_t)nU * nU * nU * sizeof(int));
    for (int i = 0; i < nU; i++) {
        for (int j = 0; j < nU; j++) {
            sum_cands_off[i][j] = total_sc;
            uint32_t Uij = upsets[i] & upsets[j];
            for (int s = 0; s < nU; s++)
                if ((upsets[s] & ~Uij) == 0 && check_pair_lt_sum(i, j, s) && check_pair_gt_sum(i, j, s))
                    sum_cands_data[total_sc++] = s;
            sum_cands_len[i][j] = total_sc - sum_cands_off[i][j];
        }
    }

    int *p23_u2 = malloc((size_t)nU * nU * nU * sizeof(int));
    int *p23_u3 = malloc((size_t)nU * nU * nU * sizeof(int));
    int p23_off[MAX_U], p23_len[MAX_U], tot_p23 = 0;
    for (int u01 = 0; u01 < nU; u01++) {
        p23_off[u01] = tot_p23;
        for (int u2 = 0; u2 < nU; u2++)
            for (int u3 = 0; u3 < nU; u3++)
                if (check_sum_lt_1_3(u01, u2, u3) && check_sum_gt_1_3(u01, u2, u3)) {
                    p23_u2[tot_p23] = u2; p23_u3[tot_p23] = u3; tot_p23++;
                }
        p23_len[u01] = tot_p23 - p23_off[u01];
    }

    for (int u0 = 0; u0 < nU; u0++) {
        for (int u1 = 0; u1 < nU; u1++) {
            uint64_t ok01[4];
            for (int w = 0; w < 4; w++) ok01[w] = ok_mask[0][u0][w] & ok_mask[1][u1][w];
            int off01 = sum_cands_off[u0][u1], len01 = sum_cands_len[u0][u1];
            for (int k01 = 0; k01 < len01; k01++) {
                int u01 = sum_cands_data[off01 + k01];
                uint64_t ok01s[4];
                for (int w = 0; w < 4; w++) ok01s[w] = ok01[w] & ok_mask[4][u01][w];
                int off23 = p23_off[u01], len23 = p23_len[u01];
                for (int k23 = 0; k23 < len23; k23++) {
                    int u2 = p23_u2[off23 + k23], u3 = p23_u3[off23 + k23];
                    uint64_t ok0123[4];
                    int pc = 0;
                    for (int w = 0; w < 4; w++) {
                        ok0123[w] = ok01s[w] & ok_mask[2][u2][w] & ok_mask[3][u3][w];
                        pc += __builtin_popcountll(ok0123[w]);
                    }
                    if (pc < 60) continue; // fast prune before u03 loop!
                    int off03 = sum_cands_off[u0][u3], len03 = sum_cands_len[u0][u3];
                    for (int k03 = 0; k03 < len03; k03++) {
                        int u03 = sum_cands_data[off03 + k03];
                        if (!check_sum_lt_1_3(u03, u1, u2) || !check_sum_gt_1_3(u03, u1, u2)) continue;
                        if (!check_b_quad(u0, u2, u01, u03)) continue;
                        add_b_group_fast(u0, u1, u2, u3, u01, u03, ok0123);
                    }
                }
            }
        }
    }

    // Unpack env_idx and dB for each BGroup, and deduplicate by env_idx!
    int *htE = malloc(HTG_SIZE * sizeof(int)); memset(htE, -1, HTG_SIZE * sizeof(int));
    int nBG_uniq = 0;
    for (int bg = 0; bg < nBG; bg++) {
        uint8_t dB[64]; memset(dB, 0, 64);
        uint16_t eidx[60];
        int tot = 0;
        for (int w = 0; w < 4; w++) {
            uint64_t m = b_groups[bg].ok_w[w];
            while (m) {
                int b = __builtin_ctzll(m);
                m &= m - 1;
                int id = (w << 6) + b;
                int p = id >> 2;
                dB[p]++;
                int mv = 0;
                for (int bi = 0; bi < 6; bi++)
                    if ((b_groups[bg].env_b[bi][w] >> b) & 1ULL) mv |= (1 << bi);
                eidx[tot++] = (uint16_t)(p * 64 + mv);
            }
        }
        uint64_t h = fnv1a(eidx, 60 * sizeof(uint16_t));
        uint32_t slot = (uint32_t)(h & HTG_MASK);
        int dup = 0;
        while (htE[slot] != -1) {
            int id = htE[slot];
            if (memcmp(b_groups[id].env_idx, eidx, 60 * sizeof(uint16_t)) == 0) { dup = 1; break; }
            slot = (slot + 1) & HTG_MASK;
        }
        if (!dup) {
            htE[slot] = nBG_uniq;
            if (nBG_uniq != bg) b_groups[nBG_uniq] = b_groups[bg];
            memcpy(b_groups[nBG_uniq].dB, dB, 64);
            memcpy(b_groups[nBG_uniq].env_idx, eidx, 60 * sizeof(uint16_t));
            nBG_uniq++;
        }
    }
    free(htE);

    clock_t t1 = clock();
    // Pack compact arrays for L1-cache-hot ai-outer, bg-inner loop!
    uint16_t *all_eidx = malloc((size_t)nBG_uniq * 60 * sizeof(uint16_t));
    uint8_t *all_dB = malloc((size_t)nBG_uniq * 64);
    for (int bg = 0; bg < nBG_uniq; bg++) {
        memcpy(&all_eidx[bg * 60], b_groups[bg].env_idx, 60 * sizeof(uint16_t));
        memcpy(&all_dB[bg * 64], b_groups[bg].dB, 64);
    }
    int best_global = 60, best_bg = -1, best_ag = -1;
    for (int ai = 0; ai < nA && best_global <= 60; ai++) {
        const uint8_t *wA = a_profs[ai].wA;
        const uint8_t *dA = a_profs[ai].dA;
        for (int bg = 0; bg < nBG_uniq; bg++) {
            const uint8_t *dB = &all_dB[bg * 64];
            int dbl = 0;
            for (int p = 0; p < 60; p++) dbl += dB[p] * dA[p];
            if (dbl <= 60) continue;
            const uint16_t *eidx = &all_eidx[bg * 60];
            int s = 0;
            for (int t = 0; t < 60; t++) s += wA[eidx[t]];
            if (s > best_global) {
                best_global = s; best_bg = bg; best_ag = ai;
                break;
            }
        }
    }
    free(all_eidx); free(all_dB);
    clock_t t2 = clock();
    fprintf(stderr, "nU=%d, nA=%d, nBG=%d->%d (enum %.2fs, chk %.2fs, tot %.2fs)\n",
            nU, nA, nBG, nBG_uniq, (double)(t1-t0)/CLOCKS_PER_SEC, (double)(t2-t1)/CLOCKS_PER_SEC, (double)(t2-t0)/CLOCKS_PER_SEC);
    printf("MAX_SCORE %d\n", best_global);
    if (best_global > 60) {
        printf("UB %u %u %u %u %u %u\n",
            upsets[b_groups[best_bg].u_rep[0]], upsets[b_groups[best_bg].u_rep[1]],
            upsets[b_groups[best_bg].u_rep[2]], upsets[b_groups[best_bg].u_rep[3]],
            upsets[b_groups[best_bg].u_rep[4]], upsets[b_groups[best_bg].u_rep[5]]);
        printf("UA %u %u %u\n",
            upsets[a_profs[best_ag].u_rep[0]], upsets[a_profs[best_ag].u_rep[1]],
            upsets[a_profs[best_ag].u_rep[2]]);
    }
    return 0;
}
