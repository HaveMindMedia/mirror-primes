/* The fable wall walk (11-29-2026). The method is the wall walk of Turaq Rayn-McLean; this file only runs it with
 * fewer landings. Built from wall-walk-demon_v1.0_11-29-2026.c (kept unedited in wall-walk-demon_v1.0_11-29-2026/).
 *
 * The method, unchanged: walls of 30, eight wings per wall: 30k + f, f in {1,7,11,13,17,19,23,29}; 2, 3, 5 are the
 * three mirrors off the wings. Blocks are the primes the walk has already named. Block r = 30 kr + fr closes wing f
 * of wall k exactly when k = kr + 30^(-1) * (fr - f) (mod r) (the wall law, Lean:
 * FableImprovements.wall_law_width). This is the universal form and it is exact for every block from
 * 7 up. The shorter k = f * fr^(-1) * kr agrees wherever kr is nonzero but is UNDEFINED AT WALL 0,
 * where blocks 7..29 sit inside the first wall, so kr = 0 and fr = r has no inverse: block 7 closes
 * wing 1 at k = 3, and 30*3 + 1 = 91 = 7 * 13. The code at the TSTART line has always carried both
 * branches; only this description was short. A
 * block's closures step through its own eight-step turn of exactly r walls. A seat is prime exactly when no block
 * with r*r <= seat closes it (Lean: FableImprovements.wall_walk_width).
 *
 * Two tools (his words: "one to disqualify huge amounts of numbers and one to laser point the primes"):
 *   THE DISQUALIFIER strikes seats in bulk and never tests one:
 *     - off-wing seats never exist (walls of 30, one byte per wall);
 *     - pre-laid patterns: blocks 7..107 laid once by the wall law over their period, then copied 16 walls at a
 *       time (the demon's five groups to 71, then pairs to 107);
 *     - strands (blocks to T48): the block's turn widened to 7r walls, m = 210t + (the 48 wings of 210 that block 7
 *       has not closed), walked as six eight-landing strands. 6/7 of the landings, same closures: a seat r*m with m
 *       closed by 7 is already closed by the pattern;
 *     - plain turns (blocks to TP): the eight-step turn of r walls, piece by piece, so pattern, strands and plain
 *       turns of a piece all stay in the first-level cache (pieces of 65536 walls);
 *     - the larger blocks walk their plain turn once per stretch.
 *     One unrolled routine (walk8) walks every turn; the wall law names each first landing; no division in the walk.
 *   THE LASER reads only what survives: 64 seats per read, popcount where a whole stretch lies under one mark,
 *     count-trailing-zeros jumps straight to each survivor where a mark falls inside. No seat is visited one by one.
 *
 * Borrowed layout (not method): segmenting into cache-sized pieces, pre-laid small-block patterns and popcount
 * counting are standard practice in segmented prime counters such as primesieve; no outside code is used.
 *
 * Ponytail build (11-29-2026), from the public wall-walk.c at 02d5ce5: patterns are laid only as far ahead as the longest
 * turn walked by piece (LA), not the longest turn of all (OV), so a piece is still in the first-level cache when its
 * blocks land; the pattern pass no longer pads its last group of four with copies. Same landings, same counts.
 *
 *   wall-walk TOP THREADS [SW] [PW] [T48] [TP] [NPAT] [MINCH]
 * Build: clang -O3 -mcpu=native -o wall-walk wall-walk-ponytail_v1.0_11-29-2026.c -lpthread
 *        clang -O3 -mcpu=native -DTRIES -o wall-walk-tries wall-walk-ponytail_v1.0_11-29-2026.c -lpthread   (-DPROF: time per part)
 */
/* GLOSSARY. Every word of mine in this file, against its nearest standard term.
 * Added 12-06-2026 at Kim Walisch's and danaj's request. Where a row says "no standard term",
 * that is the honest answer and not a claim of importance.
 *
 *   my word          nearest standard thing                      exactly equal?
 *   ---------------  ------------------------------------------  --------------
 *   wall             one block of 30 consecutive integers,        yes
 *                    i.e. one wheel-30 residue block. One byte.
 *   wing             one of the 8 residues coprime to 30:         yes
 *                    {1,7,11,13,17,19,23,29}. Seat = 30k + f.
 *   the three        the wheel primes 2, 3, 5, removed by the     yes
 *   mirrors          wheel rather than struck.
 *   seat             a candidate integer 30k + f.                 yes, IN THIS FILE.
 *                                                                 See the warning below.
 *   block            a prime already named, now used to strike.   yes
 *   landing,         a composite struck by a block, i.e. one      yes
 *   closure          multiple marked.
 *   turn             a block's full period: r walls, 8 landings.  no standard term.
 *                    The period itself is standard; treating it
 *                    as the indivisible unit is what differs.
 *   strand           a turn widened to 7r walls and walked as     no standard term
 *                    six 8-landing strands, skipping the 1/7
 *                    already closed by block 7.
 *   the wall law     the first landing of a turn in closed form:  no standard term
 *                    k = kr + 30^(-1) * (fr - f) (mod r), for
 *                    r = 30*kr + fr. Lean: wall_law_width.
 *   yard (OV)        the overflow area past the end of a          the area is standard
 *                    stretch, sized to the LONGEST TURN, whose    (Verniquet 2015;
 *                    contents are carried into the next stretch.  Oliveira e Silva).
 *                                                                 The sizing rule and
 *                                                                 the carry are the part
 *                                                                 Kim flagged as new.
 *   stretch          a segment.                                   yes
 *   piece            a cache-sized sub-segment, 65536 walls.      yes
 *   the              the striking phase.                           yes
 *   disqualifier
 *   the laser        the extraction and counting phase            yes
 *                    (popcount, count-trailing-zeros).
 *
 * WARNING, and it is a real collision, not a quibble.
 * "Seat" is used in TWO senses across my work and only one of them is in this file.
 *   in this file          a seat is a candidate integer 30k + f.
 *   in the number theory  the seat of a prime q is q - 1, and the BIRTH of q in base b is
 *                         ord_b(q). Birth divides seat, they are not the same, and swapping
 *                         one for the other is false at N = 37, which is small enough to
 *                         check by hand.
 * If you only read this file, use the first sense and ignore the second.
 *
 * ON THE BORROWED PARTS. Stated at line 24 of this file before any of this came up, and
 * repeated here: segmenting into cache-sized pieces, pre-laid small-block patterns and
 * popcount counting are standard practice in segmented prime counters such as primesieve.
 * No outside code is used. Writing past the end of the array into an overflow area was done
 * by Tristan Verniquet (2015) and in a closed-source program by Tomas Oliveira e Silva.
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <pthread.h>
#include <stdatomic.h>
#include <time.h>

typedef uint64_t u64; typedef int64_t i64; typedef uint32_t u32; typedef int32_t i32; typedef uint8_t u8; typedef uint16_t u16;
static const u32 W[9] = {1, 7, 11, 13, 17, 19, 23, 29, 31};
static int WIDX[30];
static u32 CO[8][9];
static u8 BIT[8][8];

static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + t.tv_nsec * 1e-9; }
static u64 inv(u64 a, u64 m) {
    i64 t = 0, nt = 1; u64 r = m, nr = a % m;
    while (nr) { u64 q = r / nr; i64 tt = t - (i64)q * nt; t = nt; nt = tt; u64 rr = r - q * nr; r = nr; nr = rr; }
    return t < 0 ? (u64)(t + (i64)m) : (u64)t;
}

/* ---- pre-laid patterns: a group of blocks laid over its whole period of walls ---- */
#define MAXPAT 64
#define CHP 4096
static u32 PATBLK[MAXPAT][5]; static int PATNB[MAXPAT];
static u64 PLEN[MAXPAT]; static u8 *PAT[MAXPAT]; static int NPAT = 13; static u32 PATTOP;

/* ---- blocks ---- */
static u32 *B; static u64 NB, NB0;
static u32 (*TSTART)[8];
static void walk_blocks(u64 upto) {
    u64 n = upto / 2 + 1; u8 *open = calloc(n, 1); u64 cap = 1 << 16; B = malloc(cap * 4); NB = 0;
    for (u64 m = 1; m < n; m++) {
        if (open[m]) continue;
        u64 r = 2 * m + 1; if (r > upto) break;
        if (r * r <= upto) for (u64 x = r * r; x <= upto; x += 2 * r) open[x / 2] = 1;
        if (r >= 7) { if (NB == cap) { cap *= 2; B = realloc(B, cap * 4); } B[NB++] = (u32)r; }
    }
    free(open);
    /* groups: the demon's five, then pairs of the next blocks */
    static const u32 G5[5][5] = {{7, 11, 13, 17, 19}, {23, 29, 31}, {37, 41, 43}, {47, 53, 59}, {61, 67, 71}};
    static const int N5[5] = {5, 3, 3, 3, 3};
    u64 nx = 17;                           /* B[17] = 73 */
    for (int p = 0; p < NPAT; p++) {
        if (p < 5) { PATNB[p] = N5[p]; for (int j = 0; j < N5[p]; j++) PATBLK[p][j] = G5[p][j]; }
        else { PATNB[p] = 2; PATBLK[p][0] = B[nx++]; PATBLK[p][1] = B[nx++]; }
        PATTOP = PATBLK[p][PATNB[p] - 1];
    }
    NB0 = 0; while (NB0 < NB && B[NB0] <= PATTOP) NB0++;
    TSTART = malloc(NB * sizeof *TSTART);
    for (u64 b = 0; b < NB; b++) {
        u64 r = B[b], kr = r / 30, fr = r % 30, i30 = inv(30, r);
        for (int i = 0; i < 8; i++) {
            u64 f = W[i];
            TSTART[b][i] = kr ? (u32)(f * inv(fr, r) % r * kr % r) : (u32)((r - f % r) % r * i30 % r);
        }
    }
    for (int p = 0; p < NPAT; p++) {
        u64 L = 1; for (int j = 0; j < PATNB[p]; j++) L *= PATBLK[p][j];
        PLEN[p] = L; PAT[p] = calloc(L + CHP + 64, 1);
        /* lay each block of the group by its own turn, started by the wall law (no division per seat) */
        for (int j = 0; j < PATNB[p]; j++) {
            u64 r = PATBLK[p][j], b = 0; while (B[b] != r) b++;
            for (int i = 0; i < 8; i++) for (u64 k = TSTART[b][i]; k < L; k += r) PAT[p][k] |= (u8)(1 << i);
        }
        for (u64 i = 0; i < CHP + 64; i++) PAT[p][L + i] = PAT[p][i % L];
    }
}
static void tables(void) {
    for (int x = 0; x < 30; x++) WIDX[x] = -1;
    for (int i = 0; i < 8; i++) WIDX[W[i]] = i;
    for (int c = 0; c < 8; c++) {
        u32 fr = W[c];
        for (int i = 0; i <= 8; i++) CO[c][i] = fr * W[i] / 30;
        for (int i = 0; i < 8; i++) BIT[c][i] = (u8)(1u << WIDX[fr * W[i] % 30]);
    }
}
/* first closure of block b at a wall >= kfrom and a seat >= r*r, by the wall law; *step = which of the 8 steps */
static u64 first_closure(u64 b, u64 kfrom, int *step, u64 *mp) {
    u64 r = B[b], sq = r * r / 30; if (kfrom < sq) kfrom = sq;
    u64 kc = kfrom % r, best = ~0ull; int wing = 0;
    for (int i = 0; i < 8; i++) {
        u64 t = TSTART[b][i], k = kfrom + (t >= kc ? t - kc : t + r - kc);
        if (30 * k + W[i] < r * r) k += r;
        if (k < best) { best = k; wing = i; }
    }
    u64 m = (30 * best + W[wing]) / r;
    *step = WIDX[m % 30]; *mp = m;
    return best;
}
/* ---- walk ---- */
static u64 TOP, KMAX, NS, SW, SN, PN, T48, TP, OV, LA, MINCH; static int T; static _Atomic u64 NEXT;
static u64 NCHK; static u64 CHK[24]; static _Atomic u64 COUNT[24];
static u64 NSMALL;
#ifdef TRIES
static _Atomic u64 T_WALK, T_PAT, T_SEAT, T_OPEN;
#endif

/* an eight-landing turn, unrolled. Turn 0 of a class is the plain turn: m = 30t + (the 8 wings), r walls.
 * Turns 1..6 are the six strands of the wide turn: m = 210t + (the 8 wings of 210 with m = c mod 7), 7r walls each;
 * strand 0 (m closed by 7) is never walked. Offsets from the turn's first landing: kr*a + c. */
typedef struct { u32 a[8], c[8], m0, mult; u8 bit[8]; } Turn;
static Turn TURN[8][7];
static void turns(void) {
    for (int cl = 0; cl < 8; cl++) for (int c = 0; c < 7; c++) {
        Turn *t = &TURN[cl][c]; u32 F = W[cl], P = c ? 210 : 30, n = 0, m[8];
        for (u32 x = 1; x < P; x++) if (WIDX[x % 30] >= 0 && (c == 0 || x % 7 == (u32)c)) m[n++] = x;
        t->m0 = m[0]; t->mult = P / 30;
        for (int i = 0; i < 8; i++) { t->a[i] = m[i] - m[0]; t->c[i] = F * m[i] / 30 - F * m[0] / 30; t->bit[i] = (u8)(1u << WIDX[F * m[i] % 30]); }
    }
}
typedef struct { u64 n0, n1, st0; u32 F; const Turn *t; } Grp;   /* blocks ORD[n0..n1) of one class walking one turn */
static Grp GRP[64]; static int NG, NGP;   /* groups [0, NGP) walk piece by piece, [NGP, NG) once per stretch */ static u64 *ORD, NST8;
static inline u64 walk8(u8 *S, i64 *st, const u32 *KR, u64 n0, u64 n1, i64 pe, i64 shift, i64 F, const Turn *t) {
    u64 cnt = 0;
    const u8 b0 = t->bit[0], b1 = t->bit[1], b2 = t->bit[2], b3 = t->bit[3], b4 = t->bit[4], b5 = t->bit[5], b6 = t->bit[6], b7 = t->bit[7];
    for (u64 j = n0; j < n1; j++, st++) {
        u64 kr = KR[j]; i64 step = (i64)t->mult * (30 * (i64)kr + F), k = *st;
        u64 o1 = kr * t->a[1] + t->c[1], o2 = kr * t->a[2] + t->c[2], o3 = kr * t->a[3] + t->c[3], o4 = kr * t->a[4] + t->c[4];
        u64 o5 = kr * t->a[5] + t->c[5], o6 = kr * t->a[6] + t->c[6], o7 = kr * t->a[7] + t->c[7];
        for (; k < pe; k += step) {
            u8 *p = S + k;
            p[0] |= b0; p[o1] |= b1; p[o2] |= b2; p[o3] |= b3; p[o4] |= b4; p[o5] |= b5; p[o6] |= b6; p[o7] |= b7;
            cnt++;
        }
        *st = k - shift;
    }
    return cnt;
}
static u32 *SKR;                           /* kr of the small blocks, in SORD order */

static void patfill(u8 *restrict d, u64 len, u64 *off) {
    while (len) {
        u64 m = len < CHP ? len : CHP;
        int g = 0;
        for (; g + 4 <= NPAT; g += 4) {
            const u8 *restrict a = PAT[g] + off[g], *restrict b = PAT[g + 1] + off[g + 1];
            const u8 *restrict c = PAT[g + 2] + off[g + 2], *restrict e = PAT[g + 3] + off[g + 3];
            if (g == 0) for (u64 i = 0; i < m; i++) d[i] = a[i] | b[i] | c[i] | e[i];
            else for (u64 i = 0; i < m; i++) d[i] |= a[i] | b[i] | c[i] | e[i];
        }
        for (; g < NPAT; g++) { const u8 *restrict a = PAT[g] + off[g]; for (u64 i = 0; i < m; i++) d[i] |= a[i]; }   /* the rest, no padding */
        for (g = 0; g < NPAT; g++) { off[g] += m; if (off[g] >= PLEN[g]) off[g] %= PLEN[g]; }
        d += m; len -= m;
    }
}

#ifdef TRIES
/* landings of pattern block r on wings of walls [K0, K1): seats r*m on a wing with m on a wing and r*m >= r*r */
static u64 wings_below(u64 x) { u64 c = 8 * (x / 30); for (int i = 0; i < 8; i++) if (W[i] < x % 30) c++; return c; } /* wing seats < x */
static u64 landings(u64 r, u64 K0, u64 K1) {
    u64 lo = 30 * K0, hi = 30 * K1; if (lo < r * r) lo = r * r; if (hi <= lo) return 0;
    return wings_below((hi + r - 1) / r) - wings_below((lo + r - 1) / r);
}
#endif

static int grab(u64 *s0, u64 *s1) {        /* guided chunks: big at first, shrinking to MINCH */
    u64 cur = atomic_load(&NEXT);
    for (;;) {
        if (cur >= NS) return 0;
        u64 left = NS - cur, c = left / (4 * (u64)T); if (c < MINCH) c = MINCH; if (c > left) c = left;
        if (atomic_compare_exchange_weak(&NEXT, &cur, cur + c)) { *s0 = cur; *s1 = cur + c; return 1; }
    }
}

#ifdef PROF
static double PT[8]; static double pt0;
#define P0 pt0 = now();
#define P1(i) PT[i] += now() - pt0;
#else
#define P0
#define P1(i)
#endif
static void *walk_worker(void *arg) {
    (void)arg;
    u8 *yard = calloc(2 * OV + SN + CHP + 64, 1), *S = yard + OV, *cy = calloc(OV + 64, 1);
    i64 *sm = malloc((NST8 + 1) * sizeof *sm);
    u64 *loc = calloc(NCHK, 8);
#ifdef TRIES
    u64 tw = 0, tp = 0, ts = 0, tz = 0;
#endif
    u64 s0, s1;
    while (grab(&s0, &s1)) {
        u64 KC0 = s0 * SN;
        for (int g = 0; g < NG; g++) for (u64 j = GRP[g].n0; j < GRP[g].n1; j++) {   /* the wall law names each first landing */
            u64 b = ORD[j], r = B[b], m, P = 30 * GRP[g].t->mult; int st; first_closure(b, KC0, &st, &m);
            sm[GRP[g].st0 + j - GRP[g].n0] = (i64)(r * (GRP[g].t->m0 + m / P * P) / 30) - (i64)KC0;   /* start of the turn that holds it */
        }
        memset(cy, 0, OV); memset(S + SN, 0, OV);
        for (u64 s = s0; s < s1; s++) {
            u64 K0 = s * SN, K1 = K0 + SN; if (K1 > KMAX + 1) K1 = KMAX + 1;
            u64 n = K1 - K0;
            u64 off[MAXPAT], pf = 0;
            for (int p = 0; p < NPAT; p++) off[p] = K0 % PLEN[p];
#ifdef TRIES
            for (int p = 0; p < NPAT; p++) for (int j = 0; j < PATNB[p]; j++) tp += landings(PATBLK[p][j], K0, K1);
#endif
            for (u64 p0 = 0; p0 < n; p0 += PN) {
                u64 pe = p0 + PN < n ? p0 + PN : n, want = pe + LA < n ? pe + LA : n;
                if (pf < want) {                    /* pre-laid patterns, kept LA walls (the longest piece-walked turn) ahead,
                                                       so the piece is still in the first-level cache when it is walked */
                    P0 patfill(S + pf, want - pf, off); P1(0)
                    for (u64 i = pf; i < want && i < OV; i++) S[i] |= cy[i];   /* landings carried from the last stretch */
                    pf = want;
                }
                i64 shift = pe == n ? (i64)n : 0;
                for (int g = 0; g < NGP; g++) {
                    P0 u64 t = walk8(S, sm + GRP[g].st0, SKR, GRP[g].n0, GRP[g].n1, (i64)pe, shift, GRP[g].F, GRP[g].t); P1(GRP[g].t->mult == 7 ? 1 : 2)
#ifdef TRIES
                    tw += 8 * t;
#else
                    (void)t;
#endif
                }
            }
            for (int g = NGP; g < NG; g++) {        /* middle blocks: plain turn, once per stretch */
                P0 u64 t = walk8(S, sm + GRP[g].st0, SKR, GRP[g].n0, GRP[g].n1, (i64)n, (i64)n, GRP[g].F, GRP[g].t); P1(6)
#ifdef TRIES
                tw += 8 * t;
#else
                (void)t;
#endif
            }
            P0 memcpy(cy, S + n, OV); memset(S + n, 0, OV); P1(5)
            if (K0 == 0) {                          /* 1 is not a prime; the blocks under 210 are open (their own
                                                       seat r*1 sits in the pattern or in the first wide turn) */
                S[0] |= 1;
                for (u64 b = 0; b < NB && (B[b] < 210 || B[b] <= PATTOP); b++) if (B[b] / 30 < n) S[B[b] / 30] &= (u8)~(1u << WIDX[B[b] % 30]);
            }
            /* the laser: read 64 seats at a time, jump straight to each surviving seat */
            u64 lo = 30 * K0 + 1, hi = 30 * (K1 - 1) + 29, j = 0;
            while (j < NCHK && lo > CHK[j]) j++;
            P0 if (n & 7) memset(S + n, 255, 8 - (n & 7));      /* past the last wall: nothing survives */
            u64 nw = (n + 7) / 8, open = 0;
            if (j < NCHK && hi <= CHK[j]) {                  /* whole stretch under one mark: count the survivors */
                for (u64 w = 0; w < nw; w++) { u64 x; memcpy(&x, S + 8 * w, 8); open += (u64)__builtin_popcountll(~x); }
                loc[j] += open;
            } else if (j < NCHK) {                           /* a mark inside: name each survivor */
                for (u64 w = 0; w < nw; w++) {
                    u64 x; memcpy(&x, S + 8 * w, 8);
                    for (x = ~x; x; x &= x - 1) {
                        int z = __builtin_ctzll(x); u64 seat = 30 * (K0 + 8 * w + (u64)(z >> 3)) + W[z & 7];
                        while (j < NCHK && seat > CHK[j]) j++;
                        if (j < NCHK) { loc[j]++; open++; }
                    }
                }
            }
            if (n & 7) memset(S + n, 0, 8 - (n & 7)); P1(4)
#ifdef TRIES
            ts += nw; tz += open;
#endif
        }
    }
    for (u64 q = 0; q < NCHK; q++) atomic_fetch_add(&COUNT[q], loc[q]);
#ifdef TRIES
    atomic_fetch_add(&T_WALK, tw); atomic_fetch_add(&T_PAT, tp); atomic_fetch_add(&T_SEAT, ts); atomic_fetch_add(&T_OPEN, tz);
#endif
    free(sm); free(yard); free(cy); free(loc); return NULL;
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: wall-walk-fable TOP THREADS [SW] [PW] [T48] [TP] [NPAT] [MINCH]\n"); return 1; }
    T = atoi(argv[2]); if (T < 1) T = 1; if (T > 64) T = 64;
    T48 = argc > 5 ? (u64)strtod(argv[5], NULL) : 1024;
    TP = argc > 6 ? (u64)strtod(argv[6], NULL) : 65536;
    NPAT = argc > 7 ? atoi(argv[7]) : 9; if (NPAT < 5) NPAT = 5; if (NPAT > MAXPAT) NPAT = MAXPAT;
    MINCH = argc > 8 ? (u64)atoi(argv[8]) : 4; if (MINCH < 1) MINCH = 1;
    double t0 = now(); pthread_t th[64];
    tables(); turns();
    TOP = (u64)strtod(argv[1], NULL); KMAX = TOP / 30;
    u64 root = (u64)sqrtl((long double)TOP) + 2;
    SW = argc > 3 ? (u64)atoi(argv[3]) : 20; if (SW < 10 || SW > 21) SW = 20;
    while (root + 1000 > (1ull << SW)) SW++;      /* a stretch holds the largest block's whole turn */
    SN = 1ull << SW;
    u64 PW = argc > 4 ? (u64)atoi(argv[4]) : 16; if (PW > SW) PW = SW;
    PN = 1ull << PW; NS = KMAX / SN + 1;
    walk_blocks(root + 1000);
    if (T48 > TP) T48 = TP;
    OV = ((7 * T48 > B[NB - 1] ? 7 * T48 : B[NB - 1]) + 64 + CHP) & ~(u64)(CHP - 1);   /* the longest turn */
    LA = (7 * T48 > TP ? 7 * T48 : TP) + 64;                                             /* the longest turn walked by piece */
    /* check: wall law start and the eight-step turn name the same closure, on every block-wing */
    u64 agree = 0, tried = 0;
    for (u64 b = NB0; b < NB; b++) {
        u64 r = B[b], c = (u64)WIDX[r % 30];
        for (int i = 0; i < 8; i++) {
            u64 m = 30 * (r / 30 + 1 + (u64)i) + W[i];
            u64 k = r * m / 30, f = r * m % 30; int wi = WIDX[f], st = WIDX[m % 30];
            tried++; if (k % r == TSTART[b][wi] && BIT[c][st] == (1u << wi) && k == r * (m / 30) + r / 30 + (r / 30) * (W[st] - 1) + CO[c][st] - CO[c][0]) agree++;
        }
    }
    fprintf(stderr, "wall law against the eight-step turn on %llu block-wings: %llu agree\n", (unsigned long long)tried, (unsigned long long)agree);
    if (agree != tried) return 2;
    NSMALL = NB;
    u64 ns = NSMALL - NB0, q = 0; ORD = malloc((ns + 1) * 8); SKR = malloc((ns + 1) * 4);
    for (int kind = 0; kind < 3; kind++) {   /* strand blocks, plain-turn blocks by piece, plain-turn blocks by stretch; each by class */
        if (kind == 2) NGP = NG;
        for (int c = 0; c < 8; c++) {
            u64 q0 = q;
            for (u64 b = NB0; b < NSMALL; b++) if (B[b] % 30 == W[c] && (B[b] <= T48 ? 0 : B[b] <= TP ? 1 : 2) == kind) { ORD[q] = b; SKR[q] = B[b] / 30; q++; }
            for (int k = kind ? 0 : 1; k < (kind ? 1 : 7); k++) { GRP[NG] = (Grp){q0, q, NST8, W[c], &TURN[c][k]}; NST8 += q - q0; NG++; }
        }
    }
    for (u64 p = 10; p < TOP; p *= 10) CHK[NCHK++] = p;
    CHK[NCHK++] = TOP;
    fprintf(stderr, "blocks %llu (largest %u), %llu small, %llu stretches of %llu walls, pieces %llu, patterns %d (to %u), in %.2fs\n",
            (unsigned long long)NB, B[NB - 1], (unsigned long long)ns, (unsigned long long)NS, (unsigned long long)SN, (unsigned long long)PN, NPAT, PATTOP, now() - t0);
    atomic_store(&NEXT, 0);
    for (int i = 0; i < T; i++) pthread_create(&th[i], NULL, walk_worker, NULL);
    for (int i = 0; i < T; i++) pthread_join(th[i], NULL);
    u64 run = TOP >= 5 ? 3 : TOP >= 3 ? 2 : TOP >= 2;   /* the three mirrors 2, 3, 5 that are <= TOP */
    for (u64 j = 0; j < NCHK; j++) {
        run += atomic_load(&COUNT[j]);
        printf("primes <= %llu : %llu\n", (unsigned long long)CHK[j], (unsigned long long)run);
    }
#ifdef TRIES
    u64 tw = atomic_load(&T_WALK), tp = atomic_load(&T_PAT), ts = atomic_load(&T_SEAT), tz = atomic_load(&T_OPEN);
    printf("disqualifier: walked block landings %llu (%.4f per prime), pre-laid pattern landings %llu (%.4f per prime)\n",
           (unsigned long long)tw, (double)tw / run, (unsigned long long)tp, (double)tp / run);
    printf("laser: 64-seat words read %llu (%.4f per prime), seats touched %llu (%.4f per prime)\n",
           (unsigned long long)ts, (double)ts / run, (unsigned long long)tz, (double)tz / run);
    printf("tries per prime: %.4f landings + %.4f laser = %.4f\n", (double)(tw + tp) / run, (double)(ts + tz) / run, (double)(tw + tp + ts + tz) / run);
#endif
#ifdef PROF
    printf("prof: patterns %.2f, strands %.2f, plain turns %.2f, laser %.2f, carry %.2f, middle %.2f\n", PT[0], PT[1], PT[2], PT[4], PT[5], PT[6]);
#endif
    printf("walk to %llu on %d threads (fable walls of 30): %.2fs\n", (unsigned long long)TOP, T, now() - t0);
    return 0;
}
