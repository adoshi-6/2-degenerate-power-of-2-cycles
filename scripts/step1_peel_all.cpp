#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <chrono>
#include <omp.h>

int main(int argc, char** argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: %s <edges_file>\n", argv[0]);
        return 1;
    }
    FILE* fp = fopen(argv[1], "r");
    if (!fp) { perror("fopen"); return 1; }
    int n, m;
    if (fscanf(fp, "%d %d", &n, &m) != 2) { fprintf(stderr, "bad header\n"); return 1; }
    std::vector<int> eu(m), ev(m), base_deg(n, 0);
    for (int i = 0; i < m; ++i) {
        if (fscanf(fp, "%d %d", &eu[i], &ev[i]) != 2) { fprintf(stderr, "bad edge\n"); return 1; }
        base_deg[eu[i]]++;
        base_deg[ev[i]]++;
    }
    fclose(fp);

    int min_d = base_deg[0], max_d = base_deg[0];
    for (int i = 0; i < n; ++i) {
        if (base_deg[i] < min_d) min_d = base_deg[i];
        if (base_deg[i] > max_d) max_d = base_deg[i];
    }
    if (min_d < 3) { fprintf(stderr, "min_deg=%d < 3!\n", min_d); return 1; }

    // Build CSR
    std::vector<int> head(n + 1, 0);
    for (int i = 0; i < n; ++i) head[i + 1] = head[i] + base_deg[i];
    std::vector<int> cur_pos = head;
    std::vector<int> to(2 * m);
    for (int i = 0; i < m; ++i) {
        to[cur_pos[eu[i]]++] = ev[i];
        to[cur_pos[ev[i]]++] = eu[i];
    }

    auto t0 = std::chrono::steady_clock::now();
    long long failed = 0;

    #pragma omp parallel reduction(+:failed)
    {
        std::vector<uint8_t> deg(n);
        std::vector<int> q(n);
        std::vector<uint8_t> base_deg_u8(n);
        for (int i = 0; i < n; ++i) base_deg_u8[i] = static_cast<uint8_t>(base_deg[i]);

        #pragma omp for schedule(dynamic, 1024)
        for (int e = 0; e < m; ++e) {
            memcpy(deg.data(), base_deg_u8.data(), n);
            int u = eu[e], v = ev[e];
            int qh = 0, qt = 0;
            if (--deg[u] < 3) { deg[u] = 0; q[qt++] = u; }
            if (--deg[v] < 3) { deg[v] = 0; q[qt++] = v; }

            while (qh < qt) {
                int c = q[qh++];
                int st = head[c], en = head[c + 1];
                for (int idx = st; idx < en; ++idx) {
                    int nb = to[idx];
                    if ((c == u && nb == v) || (c == v && nb == u)) continue;
                    if (deg[nb] >= 3) {
                        if (--deg[nb] < 3) {
                            deg[nb] = 0;
                            q[qt++] = nb;
                        }
                    }
                }
            }
            if (qt != n) failed++;
        }
    }

    auto t1 = std::chrono::steady_clock::now();
    double sec = std::chrono::duration<double>(t1 - t0).count();
    printf("FILE=%s n=%d m=%d min_deg=%d max_deg=%d threads=%d failed=%lld elapsed=%.2fs\n",
           argv[1], n, m, min_d, max_d, omp_get_max_threads(), failed, sec);
    return failed == 0 ? 0 : 2;
}
