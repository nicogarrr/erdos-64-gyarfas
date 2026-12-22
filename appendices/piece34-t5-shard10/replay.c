/* Independent replay of one shard of the pieza34 t=5 census (Erdos #64).
 *
 * Written from the specification in estrato5-ataque-20261222/INFORME.md
 * (sections 2 and 5) without reading the producer pipeline code.
 *
 * Input: graph6 lines (cubic connected graphs) on stdin, e.g. from
 *   minibaum5 24 3 g s m 10 64 | ./replay --n=24 --surv-out=surv10.txt
 *
 * Pipeline per graph (normal mode):
 *   - bridged cubic  -> non-Hamiltonian (a bridge cannot lie on a cycle), skip
 *   - Hamiltonian    -> skip (producer pruning theorem: a Hamiltonian cubic
 *                       forces a port path of length 23 or a 24-cycle in the
 *                       core, both incompatible with t=5, window a>=11,b<=22;
 *                       this replay validates the counts GIVEN that theorem,
 *                       and --all-del mode checks the pruning empirically at
 *                       t=8 where every deletion is processed)
 *   - non-Ham bridgeless: every edge deletion gives a core (ports = ends);
 *     eligible = core connected and bridgeless; d = port distance;
 *     survivor = no port-port simple path of length >= Lmax_thr+1;
 *     survivors with d>=6 get exact mark enumeration.
 *
 * Marks: choose t=(34-n)/2 marked non-port vertices.  A cycle/path of core
 * length l visiting s marked vertices lifts to lengths [l+s, l+2s].
 * First failure in order C4, C8, C16, C32 (interval contains the dyadic),
 * Smax>22 (max over port paths of l+2s), Smin!=11 (min over port paths of
 * l+s).  Also counts marks valid in the wider window a>=11, b<=22.
 *
 * Category pre-filter: a cycle can only witness dyadic D if
 * D-2t <= l <= D (necessary, since 0<=s<=t); the interval test itself is
 * then applied exactly.  --selftest checks filtered vs unfiltered
 * classification, bridges vs brute force, Hamiltonian vs permutations and
 * long-path existence vs brute force on small random graphs.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>

static int N;                 /* vertices in cubic graph / core */
static int T;                 /* marks t = (34-N)/2 */
static int LMAX_THR;          /* survivor iff longest port path <= this */
static int ALL_DEL = 0;       /* process deletions of every graph */
static FILE *SURV_OUT = NULL;

typedef unsigned long long ull;
static ull c_graphs, c_bridged, c_ham, c_nonham, c_nonham_bridgeless;
static ull c_elig, c_elig_d6, c_elig_nonham, c_elig_nonham_d6;
static ull c_surv, c_surv_d6, c_surv_nonham, c_surv_nonham_d6;
static ull d_hist_surv_nonham[64];
static ull d_hist_elig[64], d_hist_surv[64];
static ull ham_nodes, lmax_nodes;
static int maxpaths, maxcycles;

typedef struct {
    ull total, valid, valid_a_ge11, fail[6]; /* C4 C8 C16 C32 Smax Smin */
} MarkStats;
static MarkStats marks_d6, marks_lowd, marks_d6_nonham, marks_lowd_nonham;

static int popcnt32(uint32_t x) { return __builtin_popcount(x); }

/* ---------- graph6 ---------- */
static int decode_graph6(const char *s, uint32_t *adj) {
    int n = (unsigned char)s[0] - 63;
    if (n <= 0 || n > 30) return -1;
    for (int i = 0; i < n; i++) adj[i] = 0;
    int bit = 0;
    for (int j = 1; j < n; j++) {
        for (int i = 0; i < j; i++, bit++) {
            int ch = (unsigned char)s[1 + bit / 6] - 63;
            if ((ch >> (5 - bit % 6)) & 1) {
                adj[i] |= 1u << j;
                adj[j] |= 1u << i;
            }
        }
    }
    return n;
}
static void encode_graph6(const uint32_t *adj, int n, char *out) {
    out[0] = (char)(n + 63);
    int bit = 0, acc = 0;
    for (int j = 1; j < n; j++) {
        for (int i = 0; i < j; i++, bit++) {
            acc = (acc << 1) | ((adj[i] >> j) & 1u);
            if (bit % 6 == 5) { out[1 + bit / 6] = (char)(acc + 63); acc = 0; }
        }
    }
    if (bit % 6) out[1 + bit / 6] = (char)((acc << (6 - bit % 6)) + 63);
    out[1 + (bit + 5) / 6] = 0;
}

/* ---------- bridges (lowlink) ---------- */
static const uint32_t *b_adj;
static int b_disc[32], b_low[32], b_timer, b_bridges;
static void bridge_dfs(int v, int parent) {
    b_disc[v] = b_low[v] = ++b_timer;
    uint32_t nb = b_adj[v];
    while (nb) {
        int w = __builtin_ctz(nb); nb &= nb - 1;
        if (w == parent) continue;
        if (b_disc[w]) {
            if (b_disc[w] < b_low[v]) b_low[v] = b_disc[w];
        } else {
            bridge_dfs(w, v);
            if (b_low[w] < b_low[v]) b_low[v] = b_low[w];
            if (b_low[w] > b_disc[v]) b_bridges++;
        }
    }
}
static int count_bridges(const uint32_t *adj, int n) {
    b_adj = adj; b_timer = 0; b_bridges = 0;
    memset(b_disc, 0, sizeof b_disc);
    for (int v = 0; v < n; v++) if (!b_disc[v]) bridge_dfs(v, -1);
    return b_bridges;
}
static int connected_mask(const uint32_t *adj, int n, uint32_t verts) {
    if (!verts) return 1;
    int start = __builtin_ctz(verts);
    uint32_t reach = 1u << start, frontier = reach;
    while (frontier) {
        uint32_t nxt = 0, f = frontier;
        while (f) { int v = __builtin_ctz(f); f &= f - 1; nxt |= adj[v]; }
        nxt &= verts & ~reach;
        reach |= nxt; frontier = nxt;
    }
    (void)n;
    return reach == verts;
}
static int bfs_dist(const uint32_t *adj, int src, int dst) {
    int dist[32]; for (int i = 0; i < 32; i++) dist[i] = -1;
    int q[32], qh = 0, qt = 0;
    dist[src] = 0; q[qt++] = src;
    while (qh < qt) {
        int v = q[qh++];
        if (v == dst) return dist[v];
        uint32_t nb = adj[v];
        while (nb) { int w = __builtin_ctz(nb); nb &= nb - 1;
            if (dist[w] < 0) { dist[w] = dist[v] + 1; q[qt++] = w; } }
    }
    return -1;
}

/* ---------- Hamiltonian cycle, exact DFS ---------- */
static const uint32_t *h_adj;
static int ham_dfs(int last, uint32_t visited, int cnt) {
    ham_nodes++;
    if (cnt == N) return (h_adj[last] & 1u) != 0;
    uint32_t unvis = ((N == 32) ? 0xFFFFFFFFu : ((1u << N) - 1u)) & ~visited;
    /* every unvisited vertex reachable from last through unvisited */
    {
        uint32_t reach = h_adj[last] & unvis, frontier = reach;
        while (frontier) {
            uint32_t nxt = 0, f = frontier;
            while (f) { int v = __builtin_ctz(f); f &= f - 1; nxt |= h_adj[v]; }
            nxt &= unvis & ~reach; reach |= nxt; frontier = nxt;
        }
        if (reach != unvis) return 0;
    }
    /* degree prune: unvisited v needs >=2 neighbours in unvis+{last,0} */
    {
        uint32_t pool = unvis | (1u << last) | 1u;
        uint32_t u = unvis;
        while (u) { int v = __builtin_ctz(u); u &= u - 1;
            if (popcnt32(h_adj[v] & pool & ~(1u << v)) < 2) return 0; }
    }
    /* neighbours of last, Warnsdorff order (fewest onward moves first) */
    int cand[32], score[32], nc = 0;
    uint32_t nb = h_adj[last] & unvis;
    while (nb) { int w = __builtin_ctz(nb); nb &= nb - 1;
        cand[nc] = w; score[nc] = popcnt32(h_adj[w] & unvis & ~(1u << w)); nc++; }
    for (int i = 0; i < nc; i++)
        for (int j = i + 1; j < nc; j++)
            if (score[j] < score[i]) {
                int t1 = cand[i]; cand[i] = cand[j]; cand[j] = t1;
                int t2 = score[i]; score[i] = score[j]; score[j] = t2;
            }
    for (int i = 0; i < nc; i++)
        if (ham_dfs(cand[i], visited | (1u << cand[i]), cnt + 1)) return 1;
    return 0;
}
static int is_hamiltonian(const uint32_t *adj, int n) {
    h_adj = adj;
    int save = N; N = n;
    int r = ham_dfs(0, 1u, 1);
    N = save;
    return r;
}

/* ---------- port path of length >= target ? exact DFS ---------- */
static const uint32_t *p_adj;
static int p_target, p_dst, p_n;
static int longpath_dfs(int last, uint32_t visited, int len) {
    lmax_nodes++;
    if (last == p_dst) return len >= p_target;
    uint32_t all = (1u << p_n) - 1u;
    uint32_t unvis = all & ~visited;
    if (len + popcnt32(unvis) < p_target) return 0;
    /* dst reachable from last through unvisited */
    {
        uint32_t reach = p_adj[last] & unvis, frontier = reach;
        while (frontier) {
            uint32_t nxt = 0, f = frontier;
            while (f) { int v = __builtin_ctz(f); f &= f - 1; nxt |= p_adj[v]; }
            nxt &= unvis & ~reach; reach |= nxt; frontier = nxt;
        }
        if (!(reach & (1u << p_dst))) return 0;
    }
    /* forced omissions: unvisited v != dst with <2 neighbours in
       unvis+{last} can never be internal to the path */
    {
        int allowance = p_n - (p_target + 1); /* vertices path may omit */
        if (allowance < 0) allowance = 0;
        uint32_t pool = unvis | (1u << last);
        int forced = 0;
        uint32_t u = unvis & ~(1u << p_dst);
        while (u) { int v = __builtin_ctz(u); u &= u - 1;
            if (popcnt32(p_adj[v] & pool & ~(1u << v)) < 2) forced++; }
        if (forced > allowance) return 0;
    }
    int cand[32], score[32], nc = 0;
    uint32_t nb = p_adj[last] & unvis;
    while (nb) { int w = __builtin_ctz(nb); nb &= nb - 1;
        cand[nc] = w; score[nc] = popcnt32(p_adj[w] & unvis & ~(1u << w)); nc++; }
    /* try dst last (arriving early ends the path) */
    for (int i = 0; i < nc; i++) if (cand[i] == p_dst) score[i] = 1000;
    for (int i = 0; i < nc; i++)
        for (int j = i + 1; j < nc; j++)
            if (score[j] < score[i]) {
                int t1 = cand[i]; cand[i] = cand[j]; cand[j] = t1;
                int t2 = score[i]; score[i] = score[j]; score[j] = t2;
            }
    for (int i = 0; i < nc; i++)
        if (longpath_dfs(cand[i], visited | (1u << cand[i]), len + 1)) return 1;
    return 0;
}
static int has_long_port_path(const uint32_t *adj, int n, int src, int dst,
                              int target) {
    p_adj = adj; p_n = n; p_dst = dst; p_target = target;
    return longpath_dfs(src, 1u << src, 0);
}

/* ---------- cycles and port paths enumeration ---------- */
typedef struct { uint32_t mask; uint8_t len; } Constraint;
static Constraint *cyc = NULL, *pth = NULL;
static int ncyc, cyc_cap, npth, pth_cap;
static void push_cyc(uint32_t mask, int len) {
    if (ncyc == cyc_cap) { cyc_cap = cyc_cap ? cyc_cap * 2 : 1024;
        cyc = realloc(cyc, cyc_cap * sizeof *cyc); }
    cyc[ncyc].mask = mask; cyc[ncyc].len = (uint8_t)len; ncyc++;
}
static void push_pth(uint32_t mask, int len) {
    if (npth == pth_cap) { pth_cap = pth_cap ? pth_cap * 2 : 1024;
        pth = realloc(pth, pth_cap * sizeof *pth); }
    pth[npth].mask = mask; pth[npth].len = (uint8_t)len; npth++;
}
static const uint32_t *e_adj;
static int e_n;
/* cycles whose minimum vertex is s; direction fixed by second < last */
static void cycle_dfs(int s, int last, int second, uint32_t visited, int cnt) {
    uint32_t nb = e_adj[last];
    while (nb) {
        int w = __builtin_ctz(nb); nb &= nb - 1;
        if (w == s) {
            if (cnt >= 3 && second < last) push_cyc(visited, cnt);
        } else if (w > s && !(visited & (1u << w))) {
            cycle_dfs(s, w, cnt == 1 ? w : second, visited | (1u << w), cnt + 1);
        }
    }
}
static void path_dfs(int dst, int last, uint32_t visited, int cnt) {
    if (last == dst) { push_pth(visited, cnt - 1); return; }
    uint32_t nb = e_adj[last] & ~visited;
    while (nb) { int w = __builtin_ctz(nb); nb &= nb - 1;
        path_dfs(dst, w, visited | (1u << w), cnt + 1); }
}
static void enumerate_constraints(const uint32_t *adj, int n, int pa, int pb) {
    e_adj = adj; e_n = n; ncyc = 0; npth = 0;
    for (int s = 0; s < n; s++) cycle_dfs(s, s, -1, 1u << s, 1);
    path_dfs(pb, pa, 1u << pa, 1);
}

/* classify one mark mask; filtered=1 uses the length pre-filter */
static int classify_mark(uint32_t mark, int t, int filtered,
                         int *smin_out, int *smax_out) {
    static const int dyadic[4] = {4, 8, 16, 32};
    *smin_out = 1000; *smax_out = -1;
    for (int k = 0; k < 4; k++) {
        int D = dyadic[k];
        for (int i = 0; i < ncyc; i++) {
            int l = cyc[i].len;
            if (filtered && (l > D || l < D - 2 * t)) continue;
            int s = popcnt32(mark & cyc[i].mask);
            if (l + s <= D && D <= l + 2 * s) return k; /* fail C_D */
        }
    }
    int smin = 1000, smax = -1;
    for (int i = 0; i < npth; i++) {
        int l = pth[i].len;
        int s = popcnt32(mark & pth[i].mask);
        if (l + s < smin) smin = l + s;
        if (l + 2 * s > smax) smax = l + 2 * s;
    }
    *smin_out = smin; *smax_out = smax;
    if (smax > 22) return 4;
    if (smin != 11) return 5;
    return -1; /* valid */
}

static void add_stats(MarkStats *dst, const MarkStats *src) {
    dst->total += src->total; dst->valid += src->valid;
    dst->valid_a_ge11 += src->valid_a_ge11;
    for (int k = 0; k < 6; k++) dst->fail[k] += src->fail[k];
}
static void run_marks(const uint32_t *adj, int n, int pa, int pb, int t,
                      MarkStats *st) {
    enumerate_constraints(adj, n, pa, pb);
    if (npth > maxpaths) maxpaths = npth;
    if (ncyc > maxcycles) maxcycles = ncyc;
    int elig_v[32], m = 0;
    for (int v = 0; v < n; v++) if (v != pa && v != pb) elig_v[m++] = v;
    /* Gosper's hack over m positions choose t */
    uint32_t comb = (t == 0) ? 0 : ((1u << t) - 1u);
    uint32_t limit = 1u << m;
    while (comb < limit) {
        uint32_t mark = 0, c = comb;
        while (c) { int i = __builtin_ctz(c); c &= c - 1; mark |= 1u << elig_v[i]; }
        int smin, smax;
        int r = classify_mark(mark, t, 1, &smin, &smax);
        st->total++;
        if (r < 0) { st->valid++; st->valid_a_ge11++; }
        else {
            st->fail[r]++;
            if (r == 5 && smin > 11) st->valid_a_ge11++;
        }
        if (t == 0) break;
        uint32_t low = comb & (~comb + 1u);
        uint32_t ripple = comb + low;
        if (!ripple) break;
        comb = (((ripple ^ comb) >> 2) / low) | ripple;
    }
}

/* ---------- per-graph pipeline ---------- */
static void process_graph(const uint32_t *adj) {
    c_graphs++;
    int bridged = count_bridges(adj, N) > 0;
    if (bridged) c_bridged++;
    int ham;
    if (bridged) ham = 0;              /* bridge cannot lie on a cycle */
    else ham = is_hamiltonian(adj, N);
    if (ham) c_ham++; else c_nonham++;
    if (!ham && !bridged) c_nonham_bridgeless++;
    if (!ALL_DEL && (ham || bridged)) return;
    /* every edge deletion */
    for (int u = 0; u < N; u++) {
        uint32_t nb = adj[u] & (~0u << (u + 1));
        while (nb) {
            int v = __builtin_ctz(nb); nb &= nb - 1;
            uint32_t core[32];
            memcpy(core, adj, N * sizeof(uint32_t));
            core[u] &= ~(1u << v); core[v] &= ~(1u << u);
            uint32_t all = (1u << N) - 1u;
            if (!connected_mask(core, N, all)) continue;
            if (count_bridges(core, N) > 0) continue;
            int d = bfs_dist(core, u, v);
            c_elig++; d_hist_elig[d]++;
            if (d >= 6) c_elig_d6++;
            if (!ham) { c_elig_nonham++; if (d >= 6) c_elig_nonham_d6++; }
            if (has_long_port_path(core, N, u, v, LMAX_THR + 1)) continue;
            c_surv++; d_hist_surv[d]++;
            if (!ham) { c_surv_nonham++; d_hist_surv_nonham[d]++;
                        if (d >= 6) c_surv_nonham_d6++; }
            if (d >= 6) {
                c_surv_d6++;
                if (SURV_OUT) {
                    /* enumerate first so counts can be written */
                    enumerate_constraints(core, N, u, v);
                    char g6[64]; encode_graph6(core, N, g6);
                    fprintf(SURV_OUT, "%s %d %d d=%d paths=%d cycles=%d\n",
                            g6, u, v, d, npth, ncyc);
                }
                { MarkStats tmp = {0};
                  run_marks(core, N, u, v, T, &tmp);
                  add_stats(&marks_d6, &tmp);
                  if (!ham) add_stats(&marks_d6_nonham, &tmp); }
            } else if (ALL_DEL) {
                { MarkStats tmp = {0};
                  run_marks(core, N, u, v, T, &tmp);
                  add_stats(&marks_lowd, &tmp);
                  if (!ham) add_stats(&marks_lowd_nonham, &tmp); }
            }
        }
    }
}

/* ---------- selftest ---------- */
static uint64_t rng_state = 0x9E3779B97F4A7C15ull;
static uint32_t rnd(void) {
    rng_state ^= rng_state << 13; rng_state ^= rng_state >> 7;
    rng_state ^= rng_state << 17; return (uint32_t)(rng_state >> 32);
}
static int brute_bridges(const uint32_t *adj, int n) {
    int cnt = 0;
    for (int u = 0; u < n; u++) for (int v = u + 1; v < n; v++)
        if (adj[u] & (1u << v)) {
            uint32_t c[32]; memcpy(c, adj, n * sizeof(uint32_t));
            c[u] &= ~(1u << v); c[v] &= ~(1u << u);
            if (!connected_mask(c, n, (1u << n) - 1u)) cnt++;
        }
    return cnt;
}
static int brute_ham_rec(const uint32_t *adj, int n, int last,
                         uint32_t vis, int cnt) {
    if (cnt == n) return (adj[last] & 1u) != 0;
    for (int w = 1; w < n; w++)
        if (!(vis & (1u << w)) && (adj[last] & (1u << w)))
            if (brute_ham_rec(adj, n, w, vis | (1u << w), cnt + 1)) return 1;
    return 0;
}
static int selftest(void) {
    int fails = 0;
    /* graph6 roundtrip + bridges + ham on random graphs */
    for (int trial = 0; trial < 3000; trial++) {
        int n = 5 + rnd() % 8; /* 5..12 */
        uint32_t adj[32] = {0};
        for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++)
            if (rnd() % 100 < 35) { adj[i] |= 1u << j; adj[j] |= 1u << i; }
        char g6[64]; encode_graph6(adj, n, g6);
        uint32_t adj2[32]; int n2 = decode_graph6(g6, adj2);
        if (n2 != n || memcmp(adj, adj2, n * sizeof(uint32_t))) {
            printf("FAIL graph6 roundtrip trial=%d\n", trial); fails++;
        }
        if (connected_mask(adj, n, (1u << n) - 1u) &&
            count_bridges(adj, n) != brute_bridges(adj, n)) {
            printf("FAIL bridges trial=%d\n", trial); fails++;
        }
        if (n <= 9) {
            int save = N; N = n;
            int a = is_hamiltonian(adj, n);
            int b = brute_ham_rec(adj, n, 0, 1u, 1);
            N = save;
            if (a != b) { printf("FAIL ham trial=%d\n", trial); fails++; }
        }
    }
    /* long port path vs brute enumeration; filtered vs unfiltered marks */
    for (int trial = 0; trial < 400; trial++) {
        int n = 8 + rnd() % 7; /* 8..14 */
        uint32_t adj[32] = {0};
        for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++)
            if (rnd() % 100 < 30) { adj[i] |= 1u << j; adj[j] |= 1u << i; }
        int pa = 0, pb = n - 1;
        enumerate_constraints(adj, n, pa, pb);
        int brute_max = -1;
        for (int i = 0; i < npth; i++)
            if (pth[i].len > brute_max) brute_max = pth[i].len;
        for (int target = 1; target <= n; target++) {
            int a = has_long_port_path(adj, n, pa, pb, target);
            int b = brute_max >= target;
            if (a != b) { printf("FAIL longpath trial=%d target=%d\n",
                                 trial, target); fails++; }
        }
        int t = 1 + rnd() % 5;
        int elig_v[32], m = 0;
        for (int v = 0; v < n; v++) if (v != pa && v != pb) elig_v[m++] = v;
        if (t > m) t = m;
        uint32_t comb = (1u << t) - 1u, limit = 1u << m;
        while (comb < limit) {
            uint32_t mark = 0, c = comb;
            while (c) { int i = __builtin_ctz(c); c &= c - 1;
                        mark |= 1u << elig_v[i]; }
            int s1, s2, s3, s4;
            int rf = classify_mark(mark, t, 1, &s1, &s2);
            int ru = classify_mark(mark, t, 0, &s3, &s4);
            if (rf != ru || (rf >= 4 && (s1 != s3 || s2 != s4))) {
                printf("FAIL classify trial=%d rf=%d ru=%d\n", trial, rf, ru);
                fails++; break;
            }
            uint32_t low = comb & (~comb + 1u), ripple = comb + low;
            if (!ripple) break;
            comb = (((ripple ^ comb) >> 2) / low) | ripple;
        }
    }
    printf("selftest %s fails=%d\n", fails ? "FAIL" : "PASS", fails);
    return fails ? 1 : 0;
}

int main(int argc, char **argv) {
    N = 24;
    const char *surv_path = NULL;
    for (int i = 1; i < argc; i++) {
        if (!strncmp(argv[i], "--n=", 4)) N = atoi(argv[i] + 4);
        else if (!strcmp(argv[i], "--all-del")) ALL_DEL = 1;
        else if (!strncmp(argv[i], "--surv-out=", 11)) surv_path = argv[i] + 11;
        else if (!strcmp(argv[i], "--selftest")) return selftest();
        else { fprintf(stderr, "unknown arg %s\n", argv[i]); return 2; }
    }
    T = (34 - N) / 2;
    LMAX_THR = 29 - 2 * T;
    if (surv_path) {
        SURV_OUT = fopen(surv_path, "w");
        if (!SURV_OUT) { perror("surv-out"); return 2; }
    }
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    char line[256];
    ull bad = 0;
    while (fgets(line, sizeof line, stdin)) {
        line[strcspn(line, "\r\n")] = 0;
        if (!line[0]) continue;
        uint32_t adj[32];
        int n = decode_graph6(line, adj);
        if (n != N) { bad++; continue; }
        /* sanity: cubic */
        for (int v = 0; v < N; v++)
            if (popcnt32(adj[v]) != 3) { bad++; goto next; }
        process_graph(adj);
        next:;
    }
    if (SURV_OUT) fclose(SURV_OUT);
    clock_gettime(CLOCK_MONOTONIC, &t1);
    double wall = (t1.tv_sec - t0.tv_sec) + (t1.tv_nsec - t0.tv_nsec) / 1e9;
    printf("n=%d t=%d lmax_thr=%d all_del=%d bad=%llu\n", N, T, LMAX_THR,
           ALL_DEL, bad);
    printf("graphs=%llu bridged=%llu ham=%llu nonham=%llu "
           "nonham_bridgeless=%llu\n",
           c_graphs, c_bridged, c_ham, c_nonham, c_nonham_bridgeless);
    printf("elig=%llu elig_d>=6=%llu elig_nonham=%llu elig_nonham_d>=6=%llu\n",
           c_elig, c_elig_d6, c_elig_nonham, c_elig_nonham_d6);
    printf("surv=%llu surv_d>=6=%llu surv_nonham=%llu surv_nonham_d>=6=%llu\n",
           c_surv, c_surv_d6, c_surv_nonham, c_surv_nonham_d6);
    printf("d_hist_elig:");
    for (int d = 0; d < 64; d++) if (d_hist_elig[d])
        printf(" d%d=%llu", d, d_hist_elig[d]);
    printf("\nd_hist_surv:");
    for (int d = 0; d < 64; d++) if (d_hist_surv[d])
        printf(" d%d=%llu", d, d_hist_surv[d]);
    printf("\nd_hist_surv_nonham:");
    for (int d = 0; d < 64; d++) if (d_hist_surv_nonham[d])
        printf(" d%d=%llu", d, d_hist_surv_nonham[d]);
    printf("\nham_nodes=%llu lmax_nodes=%llu maxpaths=%d maxcycles=%d\n",
           ham_nodes, lmax_nodes, maxpaths, maxcycles);
    printf("marks_d6 total=%llu valid=%llu valid_a_ge11=%llu fail "
           "C4=%llu C8=%llu C16=%llu C32=%llu Smax=%llu Smin=%llu\n",
           marks_d6.total, marks_d6.valid, marks_d6.valid_a_ge11,
           marks_d6.fail[0], marks_d6.fail[1], marks_d6.fail[2],
           marks_d6.fail[3], marks_d6.fail[4], marks_d6.fail[5]);
    if (ALL_DEL)
        printf("marks_lowd total=%llu valid=%llu valid_a_ge11=%llu fail "
               "C4=%llu C8=%llu C16=%llu C32=%llu Smax=%llu Smin=%llu\n",
               marks_lowd.total, marks_lowd.valid, marks_lowd.valid_a_ge11,
               marks_lowd.fail[0], marks_lowd.fail[1], marks_lowd.fail[2],
               marks_lowd.fail[3], marks_lowd.fail[4], marks_lowd.fail[5]);
    if (ALL_DEL) {
        printf("marks_d6_nonham total=%llu valid=%llu valid_a_ge11=%llu fail "
               "C4=%llu C8=%llu C16=%llu C32=%llu Smax=%llu Smin=%llu\n",
               marks_d6_nonham.total, marks_d6_nonham.valid,
               marks_d6_nonham.valid_a_ge11, marks_d6_nonham.fail[0],
               marks_d6_nonham.fail[1], marks_d6_nonham.fail[2],
               marks_d6_nonham.fail[3], marks_d6_nonham.fail[4],
               marks_d6_nonham.fail[5]);
        printf("marks_lowd_nonham total=%llu valid=%llu valid_a_ge11=%llu fail "
               "C4=%llu C8=%llu C16=%llu C32=%llu Smax=%llu Smin=%llu\n",
               marks_lowd_nonham.total, marks_lowd_nonham.valid,
               marks_lowd_nonham.valid_a_ge11, marks_lowd_nonham.fail[0],
               marks_lowd_nonham.fail[1], marks_lowd_nonham.fail[2],
               marks_lowd_nonham.fail[3], marks_lowd_nonham.fail[4],
               marks_lowd_nonham.fail[5]);
    }
    printf("time_wall=%.2fs\n", wall);
    return 0;
}
