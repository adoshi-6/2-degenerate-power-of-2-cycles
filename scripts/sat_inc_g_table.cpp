#include <cadical.hpp>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <string>
#include <chrono>
#include <algorithm>
#include <set>
#include <cstdint>

struct Edge { int u, v; };

struct IncSolver {
    int h, k_min;
    int nvars;
    std::vector<std::vector<int>> eid; // eid[u][v] = 1..C(h,2)
    std::vector<Edge> edges_by_id;     // 1-indexed
    std::vector<std::vector<int>> clauses;
    CaDiCaL::Solver solver;

    IncSolver(int h_, int k_min_, bool force_min_deg2) : h(h_), k_min(k_min_) {
        eid.assign(h, std::vector<int>(h, 0));
        edges_by_id.push_back({-1, -1});
        int vid = 0;
        for (int u = 0; u < h; ++u) {
            for (int v = u + 1; v < h; ++v) {
                ++vid;
                eid[u][v] = eid[v][u] = vid;
                edges_by_id.push_back({u, v});
            }
        }
        nvars = vid;

        // WLOG: e(0, 1) = 1
        if (k_min >= 1) add_clause({eid[0][1]});

        // Optional proven WLOG when k_min >= g(h-1) + 2: total degree >= 2 for all v, and bdeg(h-1) == 2
        if (force_min_deg2) {
            for (int v = 0; v < h; ++v) {
                for (int skip = 0; skip < h; ++skip) {
                    if (skip == v) continue;
                    std::vector<int> cl;
                    for (int u = 0; u < h; ++u) {
                        if (u != v && u != skip) cl.push_back(eid[v][u]);
                    }
                    add_clause(cl);
                }
            }
        }

        // Fixed degeneracy order 0..h-1: exact biconditional s1, s2 for bdeg(v) <= 2
        std::vector<int> deficit_lits;
        for (int v = 2; v < h; ++v) {
            int s1_prev = eid[0][v];
            int s2_prev = 0;
            for (int u = 1; u < v; ++u) {
                int x = eid[u][v];
                if (s2_prev != 0) {
                    add_clause({-s2_prev, -x});
                }
                int s1_cur = new_var();
                add_clause({-s1_prev, s1_cur});
                add_clause({-x, s1_cur});
                add_clause({-s1_cur, s1_prev, x});

                int s2_cur = new_var();
                if (s2_prev != 0) {
                    add_clause({-s2_prev, s2_cur});
                    add_clause({-s1_prev, -x, s2_cur});
                    add_clause({-s2_cur, s2_prev, s1_prev});
                    add_clause({-s2_cur, s2_prev, x});
                } else {
                    add_clause({-s1_prev, -x, s2_cur});
                    add_clause({-s2_cur, s1_prev});
                    add_clause({-s2_cur, x});
                }
                s1_prev = s1_cur;
                s2_prev = s2_cur;
            }
            deficit_lits.push_back(-s1_prev);
            deficit_lits.push_back(-s2_prev);
        }

        // Cardinality: sum(deficit_lits) <= (2h - 3) - k_min
        int max_def = (2 * h - 3) - k_min;
        add_at_most_k_sinz(deficit_lits, max_def);

        // Direct C4 exclusion
        for (int a = 0; a < h; ++a)
            for (int b = a + 1; b < h; ++b)
                for (int c = b + 1; c < h; ++c)
                    for (int d = c + 1; d < h; ++d) {
                        add_clause({-eid[a][b], -eid[b][c], -eid[c][d], -eid[a][d]});
                        add_clause({-eid[a][b], -eid[b][d], -eid[c][d], -eid[a][c]});
                        add_clause({-eid[a][c], -eid[b][c], -eid[b][d], -eid[a][d]});
                    }
    }

    int new_var() { return ++nvars; }

    void add_clause(const std::vector<int>& cl) {
        clauses.push_back(cl);
        for (int lit : cl) solver.add(lit);
        solver.add(0);
    }

    void add_at_most_k_sinz(const std::vector<int>& lits, int k) {
        int n = (int)lits.size();
        if (k < 0) { add_clause({1}); add_clause({-1}); return; }
        if (k >= n) return;
        if (k == 0) {
            for (int x : lits) add_clause({-x});
            return;
        }
        std::vector<std::vector<int>> s(n, std::vector<int>(k));
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < k; ++j)
                s[i][j] = new_var();
        add_clause({-lits[0], s[0][0]});
        for (int j = 1; j < k; ++j) add_clause({-s[0][j]});
        for (int i = 1; i < n; ++i) {
            add_clause({-lits[i], s[i][0]});
            add_clause({-s[i - 1][0], s[i][0]});
            for (int j = 1; j < k; ++j) {
                add_clause({-lits[i], -s[i - 1][j - 1], s[i][j]});
                add_clause({-s[i - 1][j], s[i][j]});
            }
            add_clause({-lits[i], -s[i - 1][k - 1]});
        }
    }

    void write_cnf(const std::string& path) const {
        FILE* fp = fopen(path.c_str(), "w");
        fprintf(fp, "p cnf %d %zu\n", nvars, clauses.size());
        for (const auto& cl : clauses) {
            for (int lit : cl) fprintf(fp, "%d ", lit);
            fprintf(fp, "0\n");
        }
        fclose(fp);
    }

    // Fast bitmask DFS to find up to max_find cycles of length L in current SAT model
    void find_cycles_len(const std::vector<uint32_t>& adj, int L, int max_find,
                         std::vector<std::vector<int>>& out_cycles) const {
        if (L > h) return;
        std::vector<int> path(L);
        for (int s = 0; s < h && (int)out_cycles.size() < max_find; ++s) {
            uint32_t allowed_mask = ~((1u << (s + 1)) - 1u); // vertices > s
            path[0] = s;
            auto dfs = [&](auto& self, int u, int depth, uint32_t vis) -> void {
                if ((int)out_cycles.size() >= max_find) return;
                if (depth == L) {
                    if ((adj[u] >> s) & 1u) {
                        // Canonical orientation: path[1] < path[L-1] to avoid duplicate reversals
                        if (path[1] < path[L - 1]) {
                            out_cycles.push_back(path);
                        }
                    }
                    return;
                }
                uint32_t cands = adj[u] & allowed_mask & ~vis;
                while (cands) {
                    int nb = __builtin_ctz(cands);
                    cands &= cands - 1;
                    path[depth] = nb;
                    self(self, nb, depth + 1, vis | (1u << nb));
                    if ((int)out_cycles.size() >= max_find) return;
                }
            };
            dfs(dfs, s, 1, (1u << s));
        }
    }

    int solve_lazy(double timeout_sec, std::vector<Edge>& witness_out, int& iters_out, int& blocks_out) {
        auto t0 = std::chrono::steady_clock::now();
        iters_out = 0;
        blocks_out = 0;
        while (true) {
            double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            if (el > timeout_sec) return 0; // TIMEOUT
            iters_out++;
            int res = solver.solve();
            if (res == 20) return 20; // UNSAT
            if (res != 10) return 0;

            std::vector<uint32_t> adj(h, 0);
            std::vector<Edge> cur_edges;
            for (int id = 1; id < (int)edges_by_id.size(); ++id) {
                if (solver.val(id) > 0) {
                    int u = edges_by_id[id].u, v = edges_by_id[id].v;
                    adj[u] |= (1u << v);
                    adj[v] |= (1u << u);
                    cur_edges.push_back({u, v});
                }
            }

            std::vector<std::vector<int>> bad;
            find_cycles_len(adj, 8, 64, bad);
            if (bad.empty() && h >= 16) {
                find_cycles_len(adj, 16, 64, bad);
            }
            if (bad.empty()) {
                witness_out = cur_edges;
                return 10; // SAT (certified C4, C8, C16 free!)
            }
            for (const auto& cyc : bad) {
                int L = (int)cyc.size();
                std::vector<int> cl;
                cl.reserve(L);
                for (int i = 0; i < L; ++i) {
                    cl.push_back(-eid[cyc[i]][cyc[(i + 1) % L]]);
                }
                add_clause(cl);
                blocks_out++;
            }
        }
    }
};

int main(int argc, char** argv) {
    if (argc < 4) {
        fprintf(stderr, "Usage: %s <h> <k_min> <timeout_sec> [force_min_deg2=0|1] [dump_cnf_path]\n", argv[0]);
        return 1;
    }
    int h = atoi(argv[1]);
    int k_min = atoi(argv[2]);
    double timeout_sec = atof(argv[3]);
    bool force_d2 = (argc >= 5 && atoi(argv[4]) != 0);
    std::string dump_path = (argc >= 6) ? argv[5] : "";

    auto t0 = std::chrono::steady_clock::now();
    IncSolver inc(h, k_min, force_d2);
    std::vector<Edge> witness;
    int iters = 0, blocks = 0;
    int res = inc.solve_lazy(timeout_sec, witness, iters, blocks);
    double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();

    if (res == 20) {
        if (!dump_path.empty()) inc.write_cnf(dump_path);
        printf("RESULT=UNSAT h=%d k=%d force_d2=%d iters=%d blocks=%d elapsed=%.3fs\n",
               h, k_min, (int)force_d2, iters, blocks, el);
        return 20;
    } else if (res == 10) {
        printf("RESULT=SAT h=%d k=%d force_d2=%d iters=%d blocks=%d elapsed=%.3fs edges=",
               h, k_min, (int)force_d2, iters, blocks, el);
        for (size_t i = 0; i < witness.size(); ++i) {
            printf("%s(%d,%d)", i ? "," : "", witness[i].u, witness[i].v);
        }
        printf("\n");
        return 10;
    } else {
        printf("RESULT=TIMEOUT h=%d k=%d force_d2=%d iters=%d blocks=%d elapsed=%.3fs\n",
               h, k_min, (int)force_d2, iters, blocks, el);
        return 0;
    }
}
