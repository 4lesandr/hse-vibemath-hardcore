/*
 * src/verify_3d_exact.c
 * Independent, 100% ZERO-FLOAT, ZERO-DIVISION-IN-CW C11 verifier for 3D Hard-Core
 * Collatz-Wielandt orbit certificates.
 *
 * Strictly forbids `float`, `double`, `<math.h>`. All Collatz-Wielandt bounds
 * (`Q * Tv[i] <= P_up * v[i]` and `P_lo * v[i] <= Q * Tv[i]`) use exact unsigned
 * 128-bit integer arithmetic (`unsigned __int128`) with explicit overflow guards.
 *
 * Also supports cross-checking the single-site DP against naive O(|S|^2) matrix-vector
 * multiplication on slices with |S| <= 2500, and fault-injection flags for negative
 * controls (NC12-NC16).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef unsigned __int128 u128;

typedef struct {
    char name[64];
    int m, n, per_m, per_n;
    uint64_t num_states, num_orbits, sym_order;
    uint64_t Q, P_lo, P_up, v_min, v_max, S_v;
    uint64_t *reps;
    uint64_t *vals;
} Cert3D;

static char *read_entire_file(const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f) return NULL;
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    char *buf = (char *)malloc((size_t)sz + 1);
    if (!buf) { fclose(f); return NULL; }
    if (fread(buf, 1, (size_t)sz, f) != (size_t)sz) { free(buf); fclose(f); return NULL; }
    buf[sz] = '\0';
    fclose(f);
    return buf;
}

static int parse_u64_field(const char *json, const char *key, uint64_t *out) {
    char pat[128];
    snprintf(pat, sizeof(pat), "\"%s\"", key);
    const char *p = strstr(json, pat);
    if (!p) return 0;
    p = strchr(p + strlen(pat), ':');
    if (!p) return 0;
    p++;
    while (*p == ' ' || *p == '\t' || *p == '\n' || *p == '\r') p++;
    char *end = NULL;
    unsigned long long v = strtoull(p, &end, 10);
    if (end == p) return 0;
    *out = (uint64_t)v;
    return 1;
}

static int parse_str_field(const char *json, const char *key, char *out, size_t out_sz) {
    char pat[128];
    snprintf(pat, sizeof(pat), "\"%s\"", key);
    const char *p = strstr(json, pat);
    if (!p) return 0;
    p = strchr(p + strlen(pat), ':');
    if (!p) return 0;
    p = strchr(p, '"');
    if (!p) return 0;
    p++;
    const char *q = strchr(p, '"');
    if (!q) return 0;
    size_t len = (size_t)(q - p);
    if (len >= out_sz) len = out_sz - 1;
    memcpy(out, p, len);
    out[len] = '\0';
    return 1;
}

static uint64_t *parse_u64_array(const char *json, const char *key, uint64_t expected_len) {
    char pat[128];
    snprintf(pat, sizeof(pat), "\"%s\"", key);
    const char *p = strstr(json, pat);
    if (!p) return NULL;
    p = strchr(p + strlen(pat), '[');
    if (!p) return NULL;
    p++;
    uint64_t *arr = (uint64_t *)malloc((size_t)expected_len * sizeof(uint64_t));
    if (!arr) return NULL;
    uint64_t idx = 0;
    while (*p && *p != ']') {
        while (*p == ' ' || *p == '\t' || *p == '\n' || *p == '\r' || *p == ',') p++;
        if (*p == ']') break;
        char *end = NULL;
        unsigned long long v = strtoull(p, &end, 10);
        if (end == p || idx >= expected_len) { free(arr); return NULL; }
        arr[idx++] = (uint64_t)v;
        p = end;
    }
    if (idx != expected_len) { free(arr); return NULL; }
    return arr;
}

static int load_cert(const char *path, Cert3D *c) {
    memset(c, 0, sizeof(*c));
    char *json = read_entire_file(path);
    if (!json) return 0;
    uint64_t m, n, pm, pn;
    int ok = parse_str_field(json, "name", c->name, sizeof(c->name))
          && parse_u64_field(json, "m", &m)
          && parse_u64_field(json, "n", &n)
          && parse_u64_field(json, "per_m", &pm)
          && parse_u64_field(json, "per_n", &pn)
          && parse_u64_field(json, "num_states", &c->num_states)
          && parse_u64_field(json, "num_orbits", &c->num_orbits)
          && parse_u64_field(json, "sym_order", &c->sym_order)
          && parse_u64_field(json, "Q", &c->Q)
          && parse_u64_field(json, "P_lo", &c->P_lo)
          && parse_u64_field(json, "P_up", &c->P_up)
          && parse_u64_field(json, "v_min", &c->v_min)
          && parse_u64_field(json, "v_max", &c->v_max)
          && parse_u64_field(json, "S_v", &c->S_v);
    c->m = (int)m; c->n = (int)n; c->per_m = (int)pm; c->per_n = (int)pn;
    if (ok) {
        c->reps = parse_u64_array(json, "orbit_reps", c->num_orbits);
        c->vals = parse_u64_array(json, "orbit_vals", c->num_orbits);
        ok = (c->reps != NULL && c->vals != NULL);
    }
    free(json);
    return ok;
}

/* Independent recursive row-by-row independent-set generator in strictly sorted order */
typedef struct {
    uint64_t *data;
    size_t len, cap;
} Vec64;

static void vec_push(Vec64 *v, uint64_t x) {
    if (v->len == v->cap) {
        v->cap = v->cap ? v->cap * 2 : 1024;
        v->data = (uint64_t *)realloc(v->data, v->cap * sizeof(uint64_t));
    }
    v->data[v->len++] = x;
}

static int valid_row_1d(int n, int per_n, uint32_t r) {
    if (r & (r >> 1)) return 0;
    if (per_n && n > 1 && (r & 1u) && ((r >> (n - 1)) & 1u)) return 0;
    return 1;
}

static void dfs_rows(int row, int m, int n, int per_m,
                     const uint32_t *rows, int nrows,
                     uint32_t prev_r, uint32_t first_r, uint64_t cur,
                     Vec64 *out) {
    if (row == m) {
        vec_push(out, cur);
        return;
    }
    int shift = row * n;
    for (int i = 0; i < nrows; i++) {
        uint32_t r = rows[i];
        if (row > 0 && (r & prev_r)) continue;
        if (row == m - 1 && per_m && m > 1 && (r & first_r)) continue;
        dfs_rows(row + 1, m, n, per_m, rows, nrows,
                 r, (row == 0) ? r : first_r,
                 cur | ((uint64_t)r << shift), out);
    }
}

static int cmp_u64(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}

static int is_valid_slice_direct(int m, int n, int per_m, int per_n, uint64_t s) {
    for (int r = 0; r < m; r++) {
        for (int c = 0; c < n; c++) {
            if (!((s >> (r * n + c)) & 1ULL)) continue;
            if (r + 1 < m && ((s >> ((r + 1) * n + c)) & 1ULL)) return 0;
            if (per_m && m > 1 && r == 0 && ((s >> ((m - 1) * n + c)) & 1ULL)) return 0;
            if (c + 1 < n && ((s >> (r * n + (c + 1))) & 1ULL)) return 0;
            if (per_n && n > 1 && c == 0 && ((s >> (r * n + (n - 1))) & 1ULL)) return 0;
        }
    }
    return 1;
}

/* Precompute row tables once for fast bulk expansion */
typedef struct {
    int m, n, per_m, per_n, dr_lim, n_hsym, rsz, allow_tr;
    uint32_t *htab;
} SymCache;

static void init_sym_cache(SymCache *sc, int m, int n, int per_m, int per_n, int fault_sym) {
    sc->m = m; sc->n = n; sc->per_m = per_m; sc->per_n = per_n;
    sc->dr_lim = (per_m || fault_sym) ? m : 1;
    int dc_lim = per_n ? n : 1;
    sc->n_hsym = 2 * dc_lim;
    sc->rsz = 1 << n;
    sc->allow_tr = (m == n && per_m == per_n);
    sc->htab = (uint32_t *)malloc((size_t)sc->n_hsym * (size_t)sc->rsz * sizeof(uint32_t));
    int hi = 0;
    for (int href = 0; href < 2; href++) {
        for (int dc = 0; dc < dc_lim; dc++) {
            for (int x = 0; x < sc->rsz; x++) {
                uint32_t y = 0;
                for (int c = 0; c < n; c++) {
                    if ((x >> c) & 1) {
                        int c1 = href ? (n - 1 - c) : c;
                        int c2 = (c1 + dc) % n;
                        y |= (1u << c2);
                    }
                }
                sc->htab[hi * sc->rsz + x] = y;
            }
            hi++;
        }
    }
}

static uint64_t canon_cached(const SymCache *sc, uint64_t s) {
    uint64_t best = s;
    uint64_t rmask = (1ULL << sc->n) - 1ULL;
    for (int pass = 0; pass <= sc->allow_tr; pass++) {
        uint64_t cur = s;
        if (pass == 1) {
            cur = 0;
            for (int r = 0; r < sc->m; r++)
                for (int c = 0; c < sc->n; c++)
                    if ((s >> (r * sc->n + c)) & 1ULL)
                        cur |= (1ULL << (c * sc->m + r));
        }
        uint32_t orig_r[16];
        for (int r = 0; r < sc->m; r++) orig_r[r] = (uint32_t)((cur >> (r * sc->n)) & rmask);
        for (int h = 0; h < sc->n_hsym; h++) {
            const uint32_t *tb = &sc->htab[h * sc->rsz];
            uint32_t mr[16];
            for (int r = 0; r < sc->m; r++) mr[r] = tb[orig_r[r]];
            for (int vref = 0; vref < 2; vref++) {
                for (int dr = 0; dr < sc->dr_lim; dr++) {
                    uint64_t acc = 0;
                    for (int r = 0; r < sc->m; r++) {
                        int r1 = vref ? (sc->m - 1 - r) : r;
                        int nr = (r1 + dr) % sc->m;
                        acc |= ((uint64_t)mr[r] << (nr * sc->n));
                    }
                    if (acc < best) best = acc;
                }
            }
        }
    }
    return best;
}

static int bsearch_u64(const uint64_t *arr, uint64_t n, uint64_t key, uint64_t *idx_out) {
    uint64_t lo = 0, hi = n;
    while (lo < hi) {
        uint64_t mid = lo + ((hi - lo) >> 1);
        if (arr[mid] < key) lo = mid + 1;
        else if (key < arr[mid]) hi = mid;
        else { *idx_out = mid; return 1; }
    }
    return 0;
}

/* Exact zero-float single-site bitmask DP in u128 */
static int run_dp_u128(int m, int n, int per_m, int per_n,
                       const uint64_t *init_ks, const u128 *init_vs, size_t nstates,
                       u128 *out_tv, int fault_edge) {
    size_t cur_len = nstates;
    uint64_t *ks = (uint64_t *)malloc(cur_len * sizeof(uint64_t));
    u128 *vs = (u128 *)malloc(cur_len * sizeof(u128));
    memcpy(ks, init_ks, cur_len * sizeof(uint64_t));
    memcpy(vs, init_vs, cur_len * sizeof(u128));

    int N = m * n;
    for (int t = 0; t < N; t++) {
        int r = t / n, c = t % n;
        uint64_t adj_prev = 0;
        if (c > 0) adj_prev |= (1ULL << (t - 1));
        if (per_n && n > 1 && c == n - 1) adj_prev |= (1ULL << (r * n));
        if (r > 0) adj_prev |= (1ULL << (t - n));
        if (per_m && m > 1 && r == m - 1) adj_prev |= (1ULL << c);
        if (fault_edge && t == N - 1) {
            /* Planted NC14 fault: drop an adjacency edge on the final site */
            adj_prev = 0;
        }
        uint64_t bit = 1ULL << t;

        size_t n0 = 0, n1 = 0, na = 0;
        for (size_t i = 0; i < cur_len; i++) {
            if (ks[i] & bit) n1++;
            else {
                n0++;
                if ((ks[i] & adj_prev) == 0) na++;
            }
        }
        uint64_t *k0 = (uint64_t *)malloc((n0 + 1) * sizeof(uint64_t));
        u128 *v0 = (u128 *)malloc((n0 + 1) * sizeof(u128));
        uint64_t *k1 = (uint64_t *)malloc((n1 + 1) * sizeof(uint64_t));
        u128 *v1 = (u128 *)malloc((n1 + 1) * sizeof(u128));
        uint64_t *ka = (uint64_t *)malloc((na + 1) * sizeof(uint64_t));
        u128 *va = (u128 *)malloc((na + 1) * sizeof(u128));

        size_t i0 = 0, i1 = 0, ia = 0;
        for (size_t i = 0; i < cur_len; i++) {
            uint64_t s = ks[i];
            u128 w = vs[i];
            if (s & bit) {
                k1[i1] = s ^ bit;
                v1[i1] = w;
                i1++;
            } else {
                k0[i0] = s;
                v0[i0] = w;
                i0++;
                if ((s & adj_prev) == 0) {
                    ka[ia] = s | bit;
                    va[ia] = w;
                    ia++;
                }
            }
        }
        /* Two-pointer merge k1 into k0 */
        size_t p = 0;
        for (size_t j = 0; j < i1; j++) {
            uint64_t key = k1[j];
            while (p < i0 && k0[p] < key) p++;
            if (p >= i0 || k0[p] != key) {
                fprintf(stderr, "DP ERROR: missing hereditary key at t=%d\n", t);
                free(k0); free(v0); free(k1); free(v1); free(ka); free(va);
                free(ks); free(vs);
                return 0;
            }
            v0[p] += v1[j];
        }
        free(k1); free(v1);

        /* Merge (k0, v0) and (ka, va) in strictly increasing order */
        size_t next_len = i0 + ia;
        uint64_t *nks = (uint64_t *)malloc((next_len + 1) * sizeof(uint64_t));
        u128 *nvs = (u128 *)malloc((next_len + 1) * sizeof(u128));
        size_t a = 0, b = 0, o = 0;
        while (a < i0 && b < ia) {
            if (k0[a] < ka[b]) { nks[o] = k0[a]; nvs[o] = v0[a]; a++; o++; }
            else { nks[o] = ka[b]; nvs[o] = va[b]; b++; o++; }
        }
        while (a < i0) { nks[o] = k0[a]; nvs[o] = v0[a]; a++; o++; }
        while (b < ia) { nks[o] = ka[b]; nvs[o] = va[b]; b++; o++; }

        free(k0); free(v0); free(ka); free(va);
        free(ks); free(vs);
        ks = nks; vs = nvs; cur_len = next_len;
    }

    if (cur_len != nstates) {
        fprintf(stderr, "DP ERROR: final state count %zu != %zu\n", cur_len, nstates);
        free(ks); free(vs);
        return 0;
    }
    for (size_t i = 0; i < nstates; i++) {
        if (ks[i] != init_ks[i]) {
            fprintf(stderr, "DP ERROR: final key mismatch at %zu\n", i);
            free(ks); free(vs);
            return 0;
        }
        out_tv[i] = vs[i];
    }
    free(ks); free(vs);
    return 1;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: %s <cert.json> [--fault-val|--fault-drop|--fault-edge|--fault-ulp|--fault-sym]\n", argv[0]);
        return 2;
    }
    int fault_val = 0, fault_drop = 0, fault_edge = 0, fault_ulp = 0, fault_sym = 0;
    for (int i = 2; i < argc; i++) {
        if (strcmp(argv[i], "--fault-val") == 0) fault_val = 1;
        else if (strcmp(argv[i], "--fault-drop") == 0) fault_drop = 1;
        else if (strcmp(argv[i], "--fault-edge") == 0) fault_edge = 1;
        else if (strcmp(argv[i], "--fault-ulp") == 0) fault_ulp = 1;
        else if (strcmp(argv[i], "--fault-sym") == 0) fault_sym = 1;
    }

    Cert3D c;
    if (!load_cert(argv[1], &c)) {
        fprintf(stderr, "FAIL: could not parse %s\n", argv[1]);
        return 1;
    }

    /* Planted faults for negative controls */
    if (fault_val && c.num_orbits > 1) {
        c.vals[1] = (c.vals[1] > 1000000ULL) ? (c.vals[1] - 1000000ULL) : (c.vals[1] + 1000000ULL);
    }
    if (fault_ulp && c.P_up > 1) {
        c.P_up -= 1ULL;
    }

    /* Step 1: Independently generate all valid slices */
    uint32_t *rows = (uint32_t *)malloc((size_t)(1 << c.n) * sizeof(uint32_t));
    int nrows = 0;
    for (uint32_t r = 0; r < (1u << c.n); r++) {
        if (valid_row_1d(c.n, c.per_n, r)) rows[nrows++] = r;
    }
    Vec64 S = {NULL, 0, 0};
    dfs_rows(0, c.m, c.n, c.per_m, rows, nrows, 0, 0, 0, &S);
    free(rows);
    qsort(S.data, S.len, sizeof(uint64_t), cmp_u64);

    if (fault_drop && S.len > 1) {
        /* Planted NC13 fault: drop a valid slice */
        S.len -= 1;
    }

    if ((uint64_t)S.len != c.num_states) {
        fprintf(stderr, "FAIL [%s]: |S|=%zu != cert.num_states=%llu\n",
                c.name, S.len, (unsigned long long)c.num_states);
        return 1;
    }
    for (size_t i = 0; i < S.len; i++) {
        if (i > 0 && S.data[i] <= S.data[i - 1]) {
            fprintf(stderr, "FAIL [%s]: duplicate/unsorted slice\n", c.name);
            return 1;
        }
        if (!is_valid_slice_direct(c.m, c.n, c.per_m, c.per_n, S.data[i])) {
            fprintf(stderr, "FAIL [%s]: invalid slice bitmask\n", c.name);
            return 1;
        }
    }

    /* Step 2: Expand orbit vector and verify v_min, v_max, S_v exactly */
    SymCache sc;
    init_sym_cache(&sc, c.m, c.n, c.per_m, c.per_n, fault_sym);
    u128 *v = (u128 *)malloc(S.len * sizeof(u128));
    uint64_t obs_min = UINT64_MAX, obs_max = 0;
    u128 obs_sum = 0;
    for (size_t i = 0; i < S.len; i++) {
        uint64_t rep = canon_cached(&sc, S.data[i]);
        uint64_t idx = 0;
        if (!bsearch_u64(c.reps, c.num_orbits, rep, &idx)) {
            fprintf(stderr, "FAIL [%s]: orbit rep %llu not found for slice %llu\n",
                    c.name, (unsigned long long)rep, (unsigned long long)S.data[i]);
            return 1;
        }
        uint64_t val = c.vals[idx];
        if (val == 0) {
            fprintf(stderr, "FAIL [%s]: non-positive vector entry\n", c.name);
            return 1;
        }
        v[i] = (u128)val;
        if (val < obs_min) obs_min = val;
        if (val > obs_max) obs_max = val;
        obs_sum += (u128)val;
    }
    free(sc.htab);

    if (obs_min < c.v_min || obs_max > c.v_max || obs_sum != (u128)c.S_v) {
        fprintf(stderr, "FAIL [%s]: summary stats mismatch (min=%llu/%llu max=%llu/%llu sum=%llu/%llu)\n",
                c.name,
                (unsigned long long)obs_min, (unsigned long long)c.v_min,
                (unsigned long long)obs_max, (unsigned long long)c.v_max,
                (unsigned long long)obs_sum, (unsigned long long)c.S_v);
        return 1;
    }

    /* Step 3: Exact single-site DP Tv = T * v in u128 */
    u128 *tv = (u128 *)malloc(S.len * sizeof(u128));
    if (!run_dp_u128(c.m, c.n, c.per_m, c.per_n, S.data, v, S.len, tv, fault_edge)) {
        return 1;
    }

    /* Step 4: Cross-check DP against naive O(|S|^2) matvec for |S| <= 2500 */
    int naive_checked = 0;
    if (S.len <= 2500) {
        naive_checked = 1;
        for (size_t i = 0; i < S.len; i++) {
            u128 acc = 0;
            uint64_t xi = S.data[i];
            for (size_t j = 0; j < S.len; j++) {
                if ((xi & S.data[j]) == 0) acc += v[j];
            }
            if (acc != tv[i]) {
                fprintf(stderr, "FAIL [%s]: DP vs naive mismatch at state %zu\n", c.name, i);
                return 1;
            }
        }
    }

    /* Step 5: Exact 128-bit Collatz-Wielandt check (ZERO FLOATS, ZERO DIVISION!) */
    u128 Q128 = (u128)c.Q;
    u128 Plo128 = (u128)c.P_lo;
    u128 Pup128 = (u128)c.P_up;
    u128 max_tv = 0;
    for (size_t i = 0; i < S.len; i++) {
        if (tv[i] > max_tv) max_tv = tv[i];
        /* Overflow guard: ensure Q * tv[i] < 2^120 */
        if (tv[i] > ((u128)1 << 85) || Q128 > ((u128)1 << 35)) {
            fprintf(stderr, "FAIL [%s]: u128 overflow guard triggered\n", c.name);
            return 1;
        }
        if (Q128 * tv[i] > Pup128 * v[i]) {
            fprintf(stderr, "FAIL [%s]: CW UPPER violated at state %zu\n", c.name, i);
            return 1;
        }
        if (Plo128 * v[i] > Q128 * tv[i]) {
            fprintf(stderr, "FAIL [%s]: CW LOWER violated at state %zu\n", c.name, i);
            return 1;
        }
    }

    printf("PASS [%s]: |S|=%zu orb=%llu naive_crosscheck=%d P_lo=%llu P_up=%llu Q=%llu max_Tv=%llu\n",
           c.name, S.len, (unsigned long long)c.num_orbits, naive_checked,
           (unsigned long long)c.P_lo, (unsigned long long)c.P_up,
           (unsigned long long)c.Q, (unsigned long long)max_tv);

    free(S.data); free(v); free(tv); free(c.reps); free(c.vals);
    return 0;
}
