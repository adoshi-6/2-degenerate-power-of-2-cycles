#include <cadical.hpp>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <string>
#include <chrono>
#include <algorithm>
#include <cstdint>

struct Edge { int u, v; };

struct DirectC8Solver {
    int h, k_min;
    int nvars;
    std::vector<std::vector<int>> eid;
    std::vector<Edge> edges_by_id;
    std::vector<std::vector<int>> clauses;
    CaDiCaL::Solver solver;

    DirectC8Solver(int h_, int k_min_, bool force_min_deg2, bool direct_c8) : h(h_), k_min(k_min_) {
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

        // Sound 1-swap symmetry breaking on vertices 0 <-> 1 (100% preserves degeneracy order 0..h-1):
        // Lex-leader: (e(0,2), ..., e(0,h-1)) >=_lex (e(1,2), ..., e(1,h-1))
        if (h >= 3) {
            int eq_prev = 0; // true initially
            for (int v = 2; v < h; ++v) {
                int a = eid[0][v], b = eid[1][v];
                if (eq_prev == 0) {
                    // !(~a & b) => a | ~b
                    add_clause({a, -b});
                    if (v + 1 < h) {
                        int eq_cur = new_var();
                        // eq_cur => (a == b)  (only need eq_cur -> a|!b and eq_cur -> !a|b; actually need (a==b) -> eq_cur!)
                        // Standard lex-leader: (a == b) -> eq_cur: (!a | !b | eq_cur) & (a | b | eq_cur)
                        add_clause({-a, -b, eq_cur});
                        add_clause({a, b, eq_cur});
                        eq_prev = eq_cur;
                    }
                } else {
                    // eq_prev => (a | ~b)
                    add_clause({-eq_prev, a, -b});
                    if (v + 1 < h) {
                        int eq_cur = new_var();
                        add_clause({-eq_prev, -a, -b, eq_cur});
                        add_clause({-eq_prev, a, b, eq_cur});
                        eq_prev = eq_cur;
                    }
                }
            }
        }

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
                if (s2_prev != 0) add_clause({-s2_prev, -x});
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

        // Direct C8 exclusion (for h <= 12)
        if (direct_c8 && h >= 8) {
            std::vector<int> comb(8);
            auto gen_c8 = [&](auto& self, int idx, int start) -> void {
                if (idx == 8) {
                    // Fix comb[0] as smallest vertex; permute comb[1..7] with comb[1] < comb[7]
                    std::vector<int> perm(comb.begin() + 1, comb.end());
                    do {
                        if (perm[0] < perm[6]) {
                            add_clause({
                                -eid[comb[0]][perm[0]],
                                -eid[perm[0]][perm[1]],
                                -eid[perm[1]][perm[2]],
                                -eid[perm[2]][perm[3]],
                                -eid[perm[3]][perm[4]],
                                -eid[perm[4]][perm[5]],
                                -eid[perm[5]][perm[6]],
                                -eid[perm[6]][comb[0]]
                            });
                        }
                    } while (std::next_permutation(perm.begin(), perm.end()));
                    return;
                }
                for (int v = start; v <= h - (8 - idx); ++v) {
                    comb[idx] = v;
                    self(self, idx + 1, v + 1);
                }
            };
            gen_c8(gen_c8, 0, 0);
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
        if (k == 0) { for (int x : lits) add_clause({-x}); return; }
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
};

int main(int argc, char** argv) {
    if (argc < 5) {
        fprintf(stderr, "Usage: %s <h> <k_min> <force_d2> <direct_c8> [dump_cnf]\n", argv[0]);
        return 1;
    }
    int h = atoi(argv[1]);
    int k_min = atoi(argv[2]);
    bool force_d2 = atoi(argv[3]) != 0;
    bool direct_c8 = atoi(argv[4]) != 0;
    std::string dump_path = (argc >= 6) ? argv[5] : "";

    auto t0 = std::chrono::steady_clock::now();
    DirectC8Solver ds(h, k_min, force_d2, direct_c8);
    double t_build = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    if (!dump_path.empty()) {
        ds.write_cnf(dump_path);
        printf("DUMPED h=%d k=%d vars=%d clauses=%zu build=%.2fs path=%s\n",
               h, k_min, ds.nvars, ds.clauses.size(), t_build, dump_path.c_str());
        return 0;
    }
    int res = ds.solver.solve();
    double t_tot = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    printf("RESULT=%s h=%d k=%d vars=%d clauses=%zu build=%.2fs total=%.2fs\n",
           res == 10 ? "SAT" : (res == 20 ? "UNSAT" : "UNKNOWN"),
           h, k_min, ds.nvars, ds.clauses.size(), t_build, t_tot);
    return res;
}
