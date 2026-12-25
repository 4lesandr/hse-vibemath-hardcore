/*
 * synth_3d_certs.c
 * Synthesizes exact symmetry-invariant positive integer Collatz-Wielandt
 * certificates for 3D hard-core (independent sets on Z^3) transfer operators
 * using O(mn * |S_t|) hereditary single-site transfer DP.
 *
 * Floating-point power iteration is used ONLY as an untrusted oracle to find
 * an approximate Perron vector; the final verification and (P, Q, vMin, vMax,
 * S_v) extraction use strictly exact 128-bit unsigned integer arithmetic with
 * zero floating-point operations.
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>

typedef unsigned __int128 u128;

static void print_u128(FILE *fp, u128 x) {
    if (x == 0) { fputc('0', fp); return; }
    char buf[64];
    int n = 0;
    while (x > 0) {
        buf[n++] = (char)('0' + (int)(x % 10));
        x /= 10;
    }
    while (n > 0) fputc(buf[--n], fp);
}

static uint64_t adj[64];

static void build_adj(int m, int n, int per_m, int per_n) {
    memset(adj, 0, sizeof(adj));
    for (int r = 0; r < m; r++) {
        for (int c = 0; c < n; c++) {
            int u = r * n + c;
            if (c + 1 < n) {
                int v = r * n + (c + 1);
                adj[u] |= (1ULL << v); adj[v] |= (1ULL << u);
            } else if (per_n && n > 2) {
                int v = r * n;
                adj[u] |= (1ULL << v); adj[v] |= (1ULL << u);
            }
            if (r + 1 < m) {
                int v = (r + 1) * n + c;
                adj[u] |= (1ULL << v); adj[v] |= (1ULL << u);
            } else if (per_m && m > 2) {
                int v = c;
                adj[u] |= (1ULL << v); adj[v] |= (1ULL << u);
            }
        }
    }
}

static int cmp_u64(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}

static size_t bsearch_u64(const uint64_t *arr, size_t n, uint64_t key) {
    size_t lo = 0, hi = n;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        if (arr[mid] < key) lo = mid + 1;
        else hi = mid;
    }
    return lo;
}

static uint64_t *gen_states(int m, int n, int per_m, int per_n, size_t *out_N) {
    int n_rows = 0;
    uint64_t rows[4096];
    for (uint64_t mask = 0; mask < (1ULL << n); mask++) {
        if (mask & (mask << 1)) continue;
        if (per_n && n > 1 && (mask & 1ULL) && (mask & (1ULL << (n - 1)))) continue;
        rows[n_rows++] = mask;
    }
    size_t cap = (size_t)n_rows, cur_n = (size_t)n_rows;
    uint64_t *cur = (uint64_t *)malloc(cap * sizeof(uint64_t));
    for (int i = 0; i < n_rows; i++) cur[i] = rows[i];
    uint64_t row_mask = (1ULL << n) - 1ULL;
    for (int r = 1; r < m; r++) {
        size_t next_cap = cur_n * 3 + 1024, nxt_n = 0;
        uint64_t *nxt = (uint64_t *)malloc(next_cap * sizeof(uint64_t));
        int shift = r * n, prev_shift = (r - 1) * n;
        for (size_t i = 0; i < cur_n; i++) {
            uint64_t st = cur[i], pr = (st >> prev_shift) & row_mask;
            for (int j = 0; j < n_rows; j++) {
                if ((pr & rows[j]) == 0) {
                    if (nxt_n == next_cap) {
                        next_cap *= 2;
                        nxt = (uint64_t *)realloc(nxt, next_cap * sizeof(uint64_t));
                    }
                    nxt[nxt_n++] = st | (rows[j] << shift);
                }
            }
        }
        free(cur); cur = nxt; cur_n = nxt_n;
    }
    if (per_m && m > 1) {
        size_t w = 0; int last_shift = (m - 1) * n;
        for (size_t i = 0; i < cur_n; i++) {
            uint64_t st = cur[i];
            if (((st & row_mask) & ((st >> last_shift) & row_mask)) == 0) cur[w++] = st;
        }
        cur_n = w;
    }
    qsort(cur, cur_n, sizeof(uint64_t), cmp_u64);
    *out_N = cur_n;
    return cur;
}

typedef struct {
    int n_sym;
    size_t n_orb;
    uint64_t *reps;   /* sorted canonical orbit representatives, len n_orb */
    uint32_t *orb_id; /* orbit index for each state i in [0, N) */
    uint32_t *orb_sz; /* multiplicity of each orbit */
} OrbitInfo;

static OrbitInfo compute_orbits(int m, int n, int per_m, int per_n, const uint64_t *S, size_t N) {
    int n_sym = 0;
    int perm[512][64];
    int dr_max = per_m ? m : 1;
    int dc_max = per_n ? n : 1;
    int tr_max = (m == n && per_m == per_n) ? 2 : 1;
    for (int tr = 0; tr < tr_max; tr++)
    for (int rm = 0; rm < 2; rm++)
    for (int rn = 0; rn < 2; rn++)
    for (int dr = 0; dr < dr_max; dr++)
    for (int dc = 0; dc < dc_max; dc++) {
        for (int r = 0; r < m; r++) {
            for (int c = 0; c < n; c++) {
                int r1 = rm ? (m - 1 - r) : r;
                int c1 = rn ? (n - 1 - c) : c;
                r1 = (r1 + dr) % m;
                c1 = (c1 + dc) % n;
                int r2 = tr ? c1 : r1;
                int c2 = tr ? r1 : c1;
                perm[n_sym][r * n + c] = r2 * n + c2;
            }
        }
        n_sym++;
    }
    int mn = m * n;
    int c1 = mn < 12 ? mn : 12;
    int c2 = mn > 12 ? (mn - 12 < 12 ? mn - 12 : 12) : 0;
    int c3 = mn > 24 ? (mn - 24) : 0;
    size_t s1 = 1ULL << c1, s2 = 1ULL << c2, s3 = 1ULL << c3;
    uint64_t *t1 = (uint64_t *)malloc((size_t)n_sym * s1 * sizeof(uint64_t));
    uint64_t *t2 = c2 ? (uint64_t *)malloc((size_t)n_sym * s2 * sizeof(uint64_t)) : NULL;
    uint64_t *t3 = c3 ? (uint64_t *)malloc((size_t)n_sym * s3 * sizeof(uint64_t)) : NULL;
    for (int g = 0; g < n_sym; g++) {
        for (size_t x = 0; x < s1; x++) {
            uint64_t y = 0;
            for (int b = 0; b < c1; b++) if (x & (1ULL << b)) y |= (1ULL << perm[g][b]);
            t1[(size_t)g * s1 + x] = y;
        }
        if (c2) for (size_t x = 0; x < s2; x++) {
            uint64_t y = 0;
            for (int b = 0; b < c2; b++) if (x & (1ULL << b)) y |= (1ULL << perm[g][12 + b]);
            t2[(size_t)g * s2 + x] = y;
        }
        if (c3) for (size_t x = 0; x < s3; x++) {
            uint64_t y = 0;
            for (int b = 0; b < c3; b++) if (x & (1ULL << b)) y |= (1ULL << perm[g][24 + b]);
            t3[(size_t)g * s3 + x] = y;
        }
    }
    uint64_t *canon = (uint64_t *)malloc(N * sizeof(uint64_t));
    uint64_t m1 = s1 - 1, m2 = s2 - 1, m3 = s3 - 1;
    for (size_t i = 0; i < N; i++) {
        uint64_t st = S[i];
        uint64_t k1 = st & m1, k2 = (st >> 12) & m2, k3 = (st >> 24) & m3;
        uint64_t best = st;
        for (int g = 0; g < n_sym; g++) {
            uint64_t y = t1[(size_t)g * s1 + k1];
            if (c2) y |= t2[(size_t)g * s2 + k2];
            if (c3) y |= t3[(size_t)g * s3 + k3];
            if (y < best) best = y;
        }
        canon[i] = best;
    }
    free(t1); if (t2) free(t2); if (t3) free(t3);

    uint64_t *sorted = (uint64_t *)malloc(N * sizeof(uint64_t));
    memcpy(sorted, canon, N * sizeof(uint64_t));
    qsort(sorted, N, sizeof(uint64_t), cmp_u64);
    size_t n_orb = 0;
    for (size_t i = 0; i < N; i++) {
        if (i == 0 || sorted[i] != sorted[i - 1]) sorted[n_orb++] = sorted[i];
    }
    uint64_t *reps = (uint64_t *)malloc(n_orb * sizeof(uint64_t));
    memcpy(reps, sorted, n_orb * sizeof(uint64_t));
    free(sorted);

    uint32_t *orb_id = (uint32_t *)malloc(N * sizeof(uint32_t));
    uint32_t *orb_sz = (uint32_t *)calloc(n_orb, sizeof(uint32_t));
    for (size_t i = 0; i < N; i++) {
        size_t id = bsearch_u64(reps, n_orb, canon[i]);
        orb_id[i] = (uint32_t)id;
        orb_sz[id]++;
    }
    free(canon);

    OrbitInfo oi = { n_sym, n_orb, reps, orb_id, orb_sz };
    return oi;
}

static void merge_f64(const uint64_t *a, const double *wa, size_t na,
                      const uint64_t *b, const double *wb, size_t nb,
                      uint64_t *os, double *ow) {
    size_t i = 0, j = 0, k = 0;
    while (i < na && j < nb) {
        if (a[i] < b[j]) { os[k] = a[i]; ow[k] = wa[i]; i++; k++; }
        else             { os[k] = b[j]; ow[k] = wb[j]; j++; k++; }
    }
    while (i < na) { os[k] = a[i]; ow[k] = wa[i]; i++; k++; }
    while (j < nb) { os[k] = b[j]; ow[k] = wb[j]; j++; k++; }
}

static void merge_u64(const uint64_t *a, const uint64_t *wa, size_t na,
                      const uint64_t *b, const uint64_t *wb, size_t nb,
                      uint64_t *os, uint64_t *ow) {
    size_t i = 0, j = 0, k = 0;
    while (i < na && j < nb) {
        if (a[i] < b[j]) { os[k] = a[i]; ow[k] = wa[i]; i++; k++; }
        else             { os[k] = b[j]; ow[k] = wb[j]; j++; k++; }
    }
    while (i < na) { os[k] = a[i]; ow[k] = wa[i]; i++; k++; }
    while (j < nb) { os[k] = b[j]; ow[k] = wb[j]; j++; k++; }
}

static void dp_matvec_u64(int mn, const uint64_t *S0, size_t N,
                          const uint64_t *v_in, uint64_t *v_out,
                          uint64_t *max_intermediate_val) {
    size_t cap = N * 4 + 1024;
    uint64_t *Sa = (uint64_t *)malloc(cap * sizeof(uint64_t));
    uint64_t *wa = (uint64_t *)malloc(cap * sizeof(uint64_t));
    uint64_t *Sb = (uint64_t *)malloc(cap * sizeof(uint64_t));
    uint64_t *wb = (uint64_t *)malloc(cap * sizeof(uint64_t));
    uint64_t *Sadd = (uint64_t *)malloc(cap * sizeof(uint64_t));
    uint64_t *wadd = (uint64_t *)malloc(cap * sizeof(uint64_t));
    uint64_t *S1 = (uint64_t *)malloc(cap * sizeof(uint64_t));
    uint64_t *w1 = (uint64_t *)malloc(cap * sizeof(uint64_t));

    size_t cur_n = N;
    memcpy(Sa, S0, N * sizeof(uint64_t));
    memcpy(wa, v_in, N * sizeof(uint64_t));
    uint64_t max_v = 0;

    for (int t = 0; t < mn; t++) {
        uint64_t bit = 1ULL << t;
        uint64_t adj_prev = adj[t] & (bit - 1ULL);
        size_t n0 = 0, n1 = 0;
        for (size_t i = 0; i < cur_n; i++) {
            uint64_t s = Sa[i];
            if (s & bit) { S1[n1] = s ^ bit; w1[n1] = wa[i]; n1++; }
            else         { Sb[n0] = s;       wb[n0] = wa[i]; n0++; }
        }
        size_t nadd = 0;
        for (size_t i = 0; i < n0; i++) {
            if ((Sb[i] & adj_prev) == 0) {
                Sadd[nadd] = Sb[i] | bit;
                wadd[nadd] = wb[i];
                nadd++;
            }
        }
        size_t p = 0;
        for (size_t j = 0; j < n1; j++) {
            uint64_t key = S1[j];
            while (Sb[p] < key) p++;
            if (wb[p] > UINT64_MAX - w1[j]) {
                fprintf(stderr, "FATAL: uint64 overflow at step %d!\n", t);
                exit(2);
            }
            wb[p] += w1[j];
            if (wb[p] > max_v) max_v = wb[p];
        }
        size_t next_n = n0 + nadd;
        if (next_n > cap) {
            cap = next_n * 2;
            Sa = (uint64_t *)realloc(Sa, cap * sizeof(uint64_t));
            wa = (uint64_t *)realloc(wa, cap * sizeof(uint64_t));
            Sb = (uint64_t *)realloc(Sb, cap * sizeof(uint64_t));
            wb = (uint64_t *)realloc(wb, cap * sizeof(uint64_t));
            Sadd = (uint64_t *)realloc(Sadd, cap * sizeof(uint64_t));
            wadd = (uint64_t *)realloc(wadd, cap * sizeof(uint64_t));
            S1 = (uint64_t *)realloc(S1, cap * sizeof(uint64_t));
            w1 = (uint64_t *)realloc(w1, cap * sizeof(uint64_t));
        }
        merge_u64(Sb, wb, n0, Sadd, wadd, nadd, Sa, wa);
        cur_n = next_n;
    }
    if (cur_n != N || memcmp(Sa, S0, N * sizeof(uint64_t)) != 0) {
        fprintf(stderr, "FATAL: final state set mismatch!\n");
        exit(3);
    }
    memcpy(v_out, wa, N * sizeof(uint64_t));
    *max_intermediate_val = max_v;
    free(Sa); free(wa); free(Sb); free(wb); free(Sadd); free(wadd); free(S1); free(w1);
}

static void synthesize_cert(const char *name, int m, int n, int per_m, int per_n,
                            uint64_t scale_max, uint64_t Q_denom,
                            const char *out_path, int max_iter) {
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    build_adj(m, n, per_m, per_n);
    size_t N = 0;
    uint64_t *S0 = gen_states(m, n, per_m, per_n, &N);
    int mn = m * n;
    OrbitInfo oi = compute_orbits(m, n, per_m, per_n, S0, N);

    /* Phase 1: Floating-point power iteration (untrusted oracle) */
    double *v = (double *)malloc(N * sizeof(double));
    double inv = 1.0 / sqrt((double)N);
    for (size_t i = 0; i < N; i++) v[i] = inv;

    size_t cap = N * 4 + 1024;
    uint64_t *Sa = (uint64_t *)malloc(cap * sizeof(uint64_t));
    double   *wa = (double *)malloc(cap * sizeof(double));
    uint64_t *Sb = (uint64_t *)malloc(cap * sizeof(uint64_t));
    double   *wb = (double *)malloc(cap * sizeof(double));
    uint64_t *Sadd = (uint64_t *)malloc(cap * sizeof(uint64_t));
    double   *wadd = (double *)malloc(cap * sizeof(double));
    uint64_t *S1 = (uint64_t *)malloc(cap * sizeof(uint64_t));
    double   *w1 = (double *)malloc(cap * sizeof(double));

    for (int it = 0; it < max_iter; it++) {
        size_t cur_n = N;
        memcpy(Sa, S0, N * sizeof(uint64_t));
        memcpy(wa, v, N * sizeof(double));
        for (int t = 0; t < mn; t++) {
            uint64_t bit = 1ULL << t;
            uint64_t adj_prev = adj[t] & (bit - 1ULL);
            size_t n0 = 0, n1 = 0;
            for (size_t i = 0; i < cur_n; i++) {
                uint64_t s = Sa[i];
                if (s & bit) { S1[n1] = s ^ bit; w1[n1] = wa[i]; n1++; }
                else         { Sb[n0] = s;       wb[n0] = wa[i]; n0++; }
            }
            size_t nadd = 0;
            for (size_t i = 0; i < n0; i++) {
                if ((Sb[i] & adj_prev) == 0) {
                    Sadd[nadd] = Sb[i] | bit; wadd[nadd] = wb[i]; nadd++;
                }
            }
            size_t p = 0;
            for (size_t j = 0; j < n1; j++) {
                uint64_t key = S1[j];
                while (Sb[p] < key) p++;
                wb[p] += w1[j];
            }
            size_t next_n = n0 + nadd;
            if (next_n > cap) {
                cap = next_n * 2;
                Sa = (uint64_t *)realloc(Sa, cap * sizeof(uint64_t));
                wa = (double *)realloc(wa, cap * sizeof(double));
                Sb = (uint64_t *)realloc(Sb, cap * sizeof(uint64_t));
                wb = (double *)realloc(wb, cap * sizeof(double));
                Sadd = (uint64_t *)realloc(Sadd, cap * sizeof(uint64_t));
                wadd = (double *)realloc(wadd, cap * sizeof(double));
                S1 = (uint64_t *)realloc(S1, cap * sizeof(uint64_t));
                w1 = (double *)realloc(w1, cap * sizeof(double));
            }
            merge_f64(Sb, wb, n0, Sadd, wadd, nadd, Sa, wa);
            cur_n = next_n;
        }
        double lo = 1e99, hi = 0.0, nrm2 = 0.0;
        for (size_t i = 0; i < N; i++) {
            double r = wa[i] / v[i];
            if (r < lo) lo = r;
            if (r > hi) hi = r;
            nrm2 += wa[i] * wa[i];
        }
        double invn = 1.0 / sqrt(nrm2);
        for (size_t i = 0; i < N; i++) v[i] = wa[i] * invn;
        if ((hi - lo) / hi < 1e-12) break;
    }
    free(Sa); free(wa); free(Sb); free(wb); free(Sadd); free(wadd); free(S1); free(w1);

    /* Symmetrize v onto orbits and quantize to positive uint64 in [1, scale_max] */
    double *orb_avg = (double *)calloc(oi.n_orb, sizeof(double));
    for (size_t i = 0; i < N; i++) orb_avg[oi.orb_id[i]] += v[i];
    double vmax_f = 0.0;
    for (size_t a = 0; a < oi.n_orb; a++) {
        orb_avg[a] /= (double)oi.orb_sz[a];
        if (orb_avg[a] > vmax_f) vmax_f = orb_avg[a];
    }
    uint64_t *v_orb = (uint64_t *)malloc(oi.n_orb * sizeof(uint64_t));
    for (size_t a = 0; a < oi.n_orb; a++) {
        uint64_t q = (uint64_t)llround((orb_avg[a] / vmax_f) * (double)scale_max);
        if (q < 1) q = 1;
        v_orb[a] = q;
    }
    free(v); free(orb_avg);

    /* Phase 2: STRICT ZERO-FLOAT EXACT INTEGER VERIFICATION (u128) */
    uint64_t *v_full = (uint64_t *)malloc(N * sizeof(uint64_t));
    uint64_t *Tv_full = (uint64_t *)malloc(N * sizeof(uint64_t));
    uint64_t v_min = UINT64_MAX, v_max = 0;
    u128 S_v = 0;
    for (size_t i = 0; i < N; i++) {
        uint64_t val = v_orb[oi.orb_id[i]];
        v_full[i] = val;
        if (val < v_min) v_min = val;
        if (val > v_max) v_max = val;
        S_v += (u128)val;
    }
    uint64_t max_dp = 0;
    dp_matvec_u64(mn, S0, N, v_full, Tv_full, &max_dp);

    /* Compute EXACT P_up = max_i ceil(Q * Tv[i] / v[i]), P_lo = min_i floor(Q * Tv[i] / v[i]) */
    u128 P_up = 0, P_lo = ((u128)1 << 120);
    for (size_t i = 0; i < N; i++) {
        u128 num = (u128)Q_denom * (u128)Tv_full[i];
        u128 den = (u128)v_full[i];
        u128 up = (num + den - 1) / den;
        u128 lo = num / den;
        if (up > P_up) P_up = up;
        if (lo < P_lo) P_lo = lo;
    }
    /* Double-check exact inequalities on ALL N states! */
    for (size_t i = 0; i < N; i++) {
        u128 lhs = (u128)Q_denom * (u128)Tv_full[i];
        if (lhs > P_up * (u128)v_full[i]) { fprintf(stderr, "FAIL UP!\n"); exit(4); }
        if (P_lo * (u128)v_full[i] > lhs) { fprintf(stderr, "FAIL LO!\n"); exit(5); }
    }

    /* Write compact orbit-compressed JSON */
    FILE *fp = fopen(out_path, "w");
    if (!fp) { perror("fopen"); exit(6); }
    fprintf(fp, "{\n");
    fprintf(fp, "  \"name\": \"%s\",\n", name);
    fprintf(fp, "  \"m\": %d, \"n\": %d, \"per_m\": %d, \"per_n\": %d,\n", m, n, per_m, per_n);
    fprintf(fp, "  \"num_states\": %zu, \"num_orbits\": %zu, \"sym_order\": %d,\n", N, oi.n_orb, oi.n_sym);
    fprintf(fp, "  \"Q\": %llu,\n", (unsigned long long)Q_denom);
    fprintf(fp, "  \"P_lo\": "); print_u128(fp, P_lo); fprintf(fp, ",\n");
    fprintf(fp, "  \"P_up\": "); print_u128(fp, P_up); fprintf(fp, ",\n");
    fprintf(fp, "  \"v_min\": %llu, \"v_max\": %llu,\n", (unsigned long long)v_min, (unsigned long long)v_max);
    fprintf(fp, "  \"S_v\": "); print_u128(fp, S_v); fprintf(fp, ",\n");
    fprintf(fp, "  \"max_dp_val\": %llu,\n", (unsigned long long)max_dp);
    fprintf(fp, "  \"orbit_reps\": [");
    for (size_t a = 0; a < oi.n_orb; a++) {
        if (a) fputc(',', fp);
        fprintf(fp, "%llu", (unsigned long long)oi.reps[a]);
    }
    fprintf(fp, "],\n  \"orbit_vals\": [");
    for (size_t a = 0; a < oi.n_orb; a++) {
        if (a) fputc(',', fp);
        fprintf(fp, "%llu", (unsigned long long)v_orb[a]);
    }
    fprintf(fp, "]\n}\n");
    fclose(fp);

    clock_gettime(CLOCK_MONOTONIC, &t1);
    double dt = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);
    printf("%-12s |S|=%-9zu orb=%-7zu maxDP=%-16llu CW=[%.10f, %.10f] -> %s (%.2fs)\n",
           name, N, oi.n_orb, (unsigned long long)max_dp,
           (double)P_lo / (double)Q_denom, (double)P_up / (double)Q_denom, out_path, dt);
    fflush(stdout);

    free(S0); free(oi.reps); free(oi.orb_id); free(oi.orb_sz);
    free(v_orb); free(v_full); free(Tv_full);
}

int main(int argc, char **argv) {
    const char *dir_perm = (argc > 1) ? argv[1] : "/root/HSE_MS/creative/vibemath/certificates_3d";
    const char *dir_tmp  = (argc > 2) ? argv[2] : "/tmp/hc3d_certs";
    char path[512];

    /* Scale = 10^9 keeps max_dp < 10^15 << 2^62 (unboxed Lean 4 Nat!) and gives ~9-digit precision */
    uint64_t SCALE = 1000000000ULL;
    uint64_t Q = 1000000000ULL;

    snprintf(path, sizeof(path), "%s/torus_2x2.json", dir_perm);
    synthesize_cert("torus_2x2", 2, 2, 1, 1, SCALE, Q, path, 40);

    snprintf(path, sizeof(path), "%s/torus_4x4.json", dir_perm);
    synthesize_cert("torus_4x4", 4, 4, 1, 1, SCALE, Q, path, 40);

    snprintf(path, sizeof(path), "%s/torus_4x6.json", dir_perm);
    synthesize_cert("torus_4x6", 4, 6, 1, 1, SCALE, Q, path, 40);

    snprintf(path, sizeof(path), "%s/torus_4x8.json", dir_perm);
    synthesize_cert("torus_4x8", 4, 8, 1, 1, SCALE, Q, path, 40);

    snprintf(path, sizeof(path), "%s/torus_6x6.json", dir_perm);
    synthesize_cert("torus_6x6", 6, 6, 1, 1, SCALE, Q, path, 40);

    snprintf(path, sizeof(path), "%s/open_3x3.json", dir_perm);
    synthesize_cert("open_3x3",  3, 3, 0, 0, SCALE, Q, path, 40);

    snprintf(path, sizeof(path), "%s/open_3x5.json", dir_perm);
    synthesize_cert("open_3x5",  3, 5, 0, 0, SCALE, Q, path, 40);

    snprintf(path, sizeof(path), "%s/open_5x3.json", dir_perm);
    synthesize_cert("open_5x3",  5, 3, 0, 0, SCALE, Q, path, 40);

    snprintf(path, sizeof(path), "%s/open_5x5.json", dir_perm);
    synthesize_cert("open_5x5",  5, 5, 0, 0, SCALE, Q, path, 40);

    snprintf(path, sizeof(path), "%s/cyl_3x6.json", dir_perm);
    synthesize_cert("cyl_3x6",   3, 6, 0, 1, SCALE, Q, path, 40);

    snprintf(path, sizeof(path), "%s/cyl_3x8.json", dir_perm);
    synthesize_cert("cyl_3x8",   3, 8, 0, 1, SCALE, Q, path, 40);

    snprintf(path, sizeof(path), "%s/cyl_3x10.json", dir_perm);
    synthesize_cert("cyl_3x10",  3, 10, 0, 1, SCALE, Q, path, 40);

    /* Large max-precision certificates stored in /tmp to respect 88MB free space on / */
    snprintf(path, sizeof(path), "%s/open_5x7.json", dir_tmp);
    synthesize_cert("open_5x7",  5, 7, 0, 0, SCALE, Q, path, 45);

    snprintf(path, sizeof(path), "%s/cyl_3x12.json", dir_tmp);
    synthesize_cert("cyl_3x12",  3, 12, 0, 1, SCALE, Q, path, 45);

    return 0;
}
