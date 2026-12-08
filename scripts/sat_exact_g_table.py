#!/usr/bin/env python3
"""
Option 2: Exact SAT + LRAT Extremal Table g(h) for 2-Degenerate Power-of-2-Cycle-Free Graphs.

Computes g(h) = max |E(G)| over 2-degenerate simple graphs on h vertices with no cycle
of length 2^k (k >= 2), using:
  - Primary encoder: fixed degeneracy order 0..h-1 with exact biconditional sequential
    counters (s1, s2) for backward degree <= 2, deficit-based cardinality sum(deficit) <= 2h-3-k,
    direct C4 clauses, and lazy C8/C16 blocking.
  - LRAT proof generation and independent verification via `cadical --lrat` + `lrat-check`
    on every UNSAT optimality step k = g(h) + 1.
  - Independent validation:
      (1) Pure Python backtracking enumerator (no SAT) for h = 3..8.
      (2) Second independent SAT encoder (triple clauses for backward deg <= 2 + direct
          all-edges Sinz cardinality) for h = 3..11.
"""

from __future__ import annotations

import json
import subprocess
import sys
import time
from collections import deque
from pathlib import Path


# ---------- Exact cycle finder (finds C4, C8, C16 witnesses) ----------

def find_forbidden_cycles(h: int, edges: list[tuple[int, int]], lengths=(8, 16), max_find: int = 25) -> list[list[int]]:
    """Find up to max_find distinct simple cycles of lengths in `lengths`."""
    adj = [[] for _ in range(h)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)

    found: list[list[int]] = []
    seen_edge_sets: set[frozenset[tuple[int, int]]] = set()

    for L in lengths:
        if L > h:
            continue
        for s in range(h):
            if len(found) >= max_find:
                return found
            # BFS distances from s (only through vertices >= s)
            dist = [-1] * h
            dist[s] = 0
            q = deque([s])
            while q:
                u = q.popleft()
                if dist[u] >= L - 1:
                    continue
                for nb in adj[u]:
                    if nb > s and dist[nb] == -1:
                        dist[nb] = dist[u] + 1
                        q.append(nb)

            path = [s]
            vis = {s}

            def dfs(u: int, depth: int) -> None:
                if len(found) >= max_find:
                    return
                if depth == L:
                    if s in adj[u]:
                        es = frozenset(
                            (min(path[i], path[(i + 1) % L]), max(path[i], path[(i + 1) % L]))
                            for i in range(L)
                        )
                        if es not in seen_edge_sets:
                            seen_edge_sets.add(es)
                            found.append(list(path))
                    return
                rem = L - depth
                for nb in adj[u]:
                    if nb <= s or nb in vis:
                        continue
                    d_nb = dist[nb]
                    if d_nb == -1 or d_nb > rem:
                        continue
                    vis.add(nb)
                    path.append(nb)
                    dfs(nb, depth + 1)
                    path.pop()
                    vis.remove(nb)

            dfs(s, 1)
    return found


def verify_graph_valid(h: int, edges: list[tuple[int, int]]) -> bool:
    """Independent verification: simple, 2-degenerate, and zero C4/C8/C16."""
    adj = [set() for _ in range(h)]
    for u, v in edges:
        if u == v or v in adj[u]:
            return False
        adj[u].add(v)
        adj[v].add(u)
    # Peel 2-degeneracy
    deg = [len(s) for s in adj]
    alive = [True] * h
    q = deque(i for i in range(h) if deg[i] <= 2)
    peeled = 0
    while q:
        u = q.popleft()
        if not alive[u]:
            continue
        alive[u] = False
        peeled += 1
        for nb in adj[u]:
            if alive[nb]:
                deg[nb] -= 1
                if deg[nb] == 2:
                    q.append(nb)
    if peeled != h:
        return False
    bad = find_forbidden_cycles(h, edges, lengths=(4, 8, 16), max_find=1)
    return len(bad) == 0


# ---------- Primary Encoder (Exact biconditional s1/s2 + deficit Sinz counter) ----------

class CNFBuilder:
    def __init__(self, n_base: int):
        self.nvars = n_base
        self.clauses: list[list[int]] = []

    def new_var(self) -> int:
        self.nvars += 1
        return self.nvars

    def add(self, *lits: int) -> None:
        self.clauses.append(list(lits))

    def add_at_most_k_sinz(self, lits: list[int], k: int) -> None:
        """Exact Sinz sequential counter: sum(lits) <= k."""
        n = len(lits)
        if k < 0:
            self.add(1)
            self.add(-1)
            return
        if k >= n:
            return
        if k == 0:
            for x in lits:
                self.add(-x)
            return
        # s[i][j] = "at least j+1 of lits[0..i] are true" for i in 0..n-1, j in 0..k-1
        s = [[self.new_var() for _ in range(k)] for _ in range(n)]
        # i = 0
        self.add(-lits[0], s[0][0])
        for j in range(1, k):
            self.add(-s[0][j])
        # i = 1..n-1
        for i in range(1, n):
            self.add(-lits[i], s[i][0])
            self.add(-s[i - 1][0], s[i][0])
            for j in range(1, k):
                self.add(-lits[i], -s[i - 1][j - 1], s[i][j])
                self.add(-s[i - 1][j], s[i][j])
            self.add(-lits[i], -s[i - 1][k - 1])

    def write_dimacs(self, path: Path) -> None:
        with path.open("w", encoding="ascii", newline="\n") as f:
            f.write(f"p cnf {self.nvars} {len(self.clauses)}\n")
            for cl in self.clauses:
                f.write(" ".join(map(str, cl)) + " 0\n")


def build_primary_cnf(h: int, k_min: int, extra_blocks: list[list[int]]) -> tuple[CNFBuilder, dict[tuple[int, int], int]]:
    edge_var: dict[tuple[int, int], int] = {}
    vid = 0
    for u in range(h):
        for v in range(u + 1, h):
            vid += 1
            edge_var[(u, v)] = vid
    cnf = CNFBuilder(vid)

    # WLOG: e(0, 1) = 1 (valid whenever k_min >= 1)
    if k_min >= 1:
        cnf.add(edge_var[(0, 1)])

    # For each v in 2..h-1: exact biconditional sequential counter for backward degree <= 2
    # Produces s1_v (bdeg >= 1) and s2_v (bdeg >= 2), so deficit = (!s1_v) + (!s2_v).
    deficit_lits: list[int] = []
    for v in range(2, h):
        xs = [edge_var[(u, v)] for u in range(v)]
        # i = 0
        s1_prev = xs[0]
        s2_prev = None
        for x in xs[1:]:
            if s2_prev is not None:
                # Forbid bdeg >= 3: !(s2_prev & x)
                cnf.add(-s2_prev, -x)
            # s1_cur <=> (s1_prev | x)
            s1_cur = cnf.new_var()
            cnf.add(-s1_prev, s1_cur)
            cnf.add(-x, s1_cur)
            cnf.add(-s1_cur, s1_prev, x)
            # s2_cur <=> (s2_prev | (s1_prev & x))
            s2_cur = cnf.new_var()
            if s2_prev is not None:
                cnf.add(-s2_prev, s2_cur)
                cnf.add(-s1_prev, -x, s2_cur)
                cnf.add(-s2_cur, s2_prev, s1_prev)
                cnf.add(-s2_cur, s2_prev, x)
            else:
                # s2_cur <=> (s1_prev & x)
                cnf.add(-s1_prev, -x, s2_cur)
                cnf.add(-s2_cur, s1_prev)
                cnf.add(-s2_cur, x)
            s1_prev = s1_cur
            s2_prev = s2_cur
        assert s2_prev is not None
        deficit_lits.append(-s1_prev)
        deficit_lits.append(-s2_prev)

    # Cardinality: |E| >= k_min  <=>  sum(deficit_lits) <= (2h - 3) - k_min
    max_deficit = (2 * h - 3) - k_min
    if max_deficit < 0:
        cnf.add(1)
        cnf.add(-1)
    else:
        cnf.add_at_most_k_sinz(deficit_lits, max_deficit)

    # Direct C4 exclusion
    for a in range(h):
        for b in range(a + 1, h):
            eab = edge_var[(a, b)]
            for c in range(b + 1, h):
                eac = edge_var[(a, c)]
                ebc = edge_var[(b, c)]
                for d in range(c + 1, h):
                    ead = edge_var[(a, d)]
                    ebd = edge_var[(b, d)]
                    ecd = edge_var[(c, d)]
                    # 3 distinct 4-cycles on {a,b,c,d}: a-b-c-d, a-b-d-c, a-c-b-d
                    cnf.add(-eab, -ebc, -ecd, -ead)
                    cnf.add(-eab, -ebd, -ecd, -eac)
                    cnf.add(-eac, -ebc, -ebd, -ead)

    for cl in extra_blocks:
        cnf.clauses.append(cl)

    return cnf, edge_var


# ---------- Second Independent Encoder (Triple clauses + direct all-edges Sinz) ----------

def build_secondary_cnf(h: int, k_min: int, extra_blocks: list[list[int]]) -> tuple[CNFBuilder, dict[tuple[int, int], int]]:
    edge_var: dict[tuple[int, int], int] = {}
    vid = 0
    for u in range(h):
        for v in range(u + 1, h):
            vid += 1
            edge_var[(u, v)] = vid
    cnf = CNFBuilder(vid)

    # 2-degeneracy via direct triple exclusions for every v >= 3
    for v in range(3, h):
        for u1 in range(v):
            for u2 in range(u1 + 1, v):
                for u3 in range(u2 + 1, v):
                    cnf.add(-edge_var[(u1, v)], -edge_var[(u2, v)], -edge_var[(u3, v)])

    # Direct cardinality: at most (C(h,2) - k_min) non-edges
    all_non_edges = [-edge_var[(u, v)] for u in range(h) for v in range(u + 1, h)]
    cnf.add_at_most_k_sinz(all_non_edges, len(all_non_edges) - k_min)

    # Direct C4 exclusion
    for a in range(h):
        for b in range(a + 1, h):
            for c in range(b + 1, h):
                for d in range(c + 1, h):
                    cnf.add(-edge_var[(a, b)], -edge_var[(b, c)], -edge_var[(c, d)], -edge_var[(a, d)])
                    cnf.add(-edge_var[(a, b)], -edge_var[(b, d)], -edge_var[(c, d)], -edge_var[(a, c)])
                    cnf.add(-edge_var[(a, c)], -edge_var[(b, c)], -edge_var[(b, d)], -edge_var[(a, d)])

    for cl in extra_blocks:
        cnf.clauses.append(cl)
    return cnf, edge_var


# ---------- Run CaDiCaL + optional LRAT verification ----------

def run_cadical(cnf_path: Path, lrat_path: Path | None = None, timeout_sec: int = 120) -> tuple[str, set[int]]:
    cmd = ["cadical", "-q"]
    if lrat_path is not None:
        cmd.extend(["--lrat", "--no-binary", str(cnf_path), str(lrat_path)])
    else:
        cmd.append(str(cnf_path))
    try:
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout_sec)
    except subprocess.TimeoutExpired:
        return "TIMEOUT", set()
    if proc.returncode == 20:
        return "UNSAT", set()
    if proc.returncode == 10:
        trues: set[int] = set()
        for line in proc.stdout.splitlines():
            if line.startswith("v "):
                for tok in line.split()[1:]:
                    val = int(tok)
                    if val > 0:
                        trues.add(val)
        return "SAT", trues
    raise RuntimeError(f"Unexpected cadical exit {proc.returncode}: {proc.stderr}")


def solve_decision(h: int, k_min: int, workdir: Path, encoder: str = "primary",
                   verify_lrat: bool = False, timeout_per_call: int = 120,
                   total_timeout: int = 300) -> dict:
    t0 = time.perf_counter()
    blocks: list[list[int]] = []
    iters = 0
    builder = build_primary_cnf if encoder == "primary" else build_secondary_cnf

    while True:
        if time.perf_counter() - t0 > total_timeout:
            return {"status": "TIMEOUT", "iters": iters, "blocks": len(blocks), "elapsed": round(time.perf_counter() - t0, 2)}
        iters += 1
        cnf, edge_var = builder(h, k_min, blocks)
        cnf_path = workdir / f"h{h}_k{k_min}_{encoder}.cnf"
        cnf.write_dimacs(cnf_path)
        rem_t = max(5, int(total_timeout - (time.perf_counter() - t0)))
        status, trues = run_cadical(cnf_path, lrat_path=None, timeout_sec=min(timeout_per_call, rem_t))

        if status == "TIMEOUT":
            return {"status": "TIMEOUT", "iters": iters, "blocks": len(blocks), "elapsed": round(time.perf_counter() - t0, 2)}

        if status == "UNSAT":
            lrat_ok = False
            if verify_lrat:
                lrat_path = workdir / f"h{h}_k{k_min}_{encoder}.lrat"
                st2, _ = run_cadical(cnf_path, lrat_path=lrat_path, timeout_sec=timeout_per_call)
                assert st2 == "UNSAT"
                chk = subprocess.run(["lrat-check", str(cnf_path), str(lrat_path)], capture_output=True, text=True)
                lrat_ok = (chk.returncode == 0 and "VERIFIED" in chk.stdout)
                assert lrat_ok, f"LRAT check failed: {chk.stdout} {chk.stderr}"
                lrat_path.unlink(missing_ok=True)
            cnf_path.unlink(missing_ok=True)
            return {
                "status": "UNSAT",
                "iters": iters,
                "blocks": len(blocks),
                "lrat_verified": lrat_ok,
                "elapsed": round(time.perf_counter() - t0, 2),
            }

        # SAT: extract edges and check for C8/C16
        edges = [e for e, v in edge_var.items() if v in trues]
        bad_cycles = find_forbidden_cycles(h, edges, lengths=(8, 16), max_find=25)
        if not bad_cycles:
            assert verify_graph_valid(h, edges), "Witness failed independent verification!"
            cnf_path.unlink(missing_ok=True)
            return {
                "status": "SAT",
                "edges": edges,
                "iters": iters,
                "blocks": len(blocks),
                "elapsed": round(time.perf_counter() - t0, 2),
            }
        for cyc in bad_cycles:
            L = len(cyc)
            cl = [-edge_var[(min(cyc[i], cyc[(i + 1) % L]), max(cyc[i], cyc[(i + 1) % L]))] for i in range(L)]
            blocks.append(cl)


# ---------- Independent Pure-Python Enumerator for h = 3..8 ----------

def exact_enum_small(h: int) -> int:
    """Exhaustive branch-and-bound over all 2-degenerate graphs on h vertices (no SAT)."""
    # Place vertices 0..h-1 in degeneracy order: vertex v chooses 0, 1, or 2 neighbors in 0..v-1.
    # Fix edge (0,1) present (WLOG for h >= 2).
    adj = [0] * h
    adj[0] |= (1 << 1)
    adj[1] |= (1 << 0)
    best = 1

    def has_c4_at(v: int, u1: int, u2: int) -> bool:
        # Adding (u1,v) and (u2,v) creates a C4 iff u1 and u2 share a common neighbor != v
        return (adj[u1] & adj[u2]) != 0

    def dfs(v: int, cur_e: int) -> None:
        nonlocal best
        if cur_e + 2 * (h - v) <= best:
            return
        if v == h:
            # Verify no C8 (C4 already excluded incrementally!)
            edges = [(a, b) for a in range(h) for b in range(a + 1, h) if (adj[a] >> b) & 1]
            if not find_forbidden_cycles(h, edges, lengths=(8,), max_find=1):
                if cur_e > best:
                    best = cur_e
            return
        # Option 1: 2 earlier neighbors (u1, u2)
        for u1 in range(v):
            for u2 in range(u1 + 1, v):
                if has_c4_at(v, u1, u2):
                    continue
                adj[u1] |= (1 << v); adj[v] |= (1 << u1)
                adj[u2] |= (1 << v); adj[v] |= (1 << u2)
                dfs(v + 1, cur_e + 2)
                adj[u1] ^= (1 << v); adj[v] ^= (1 << u1)
                adj[u2] ^= (1 << v); adj[v] ^= (1 << u2)
        # Option 2: 1 earlier neighbor (u1)
        if cur_e + 1 + 2 * (h - v - 1) > best:
            for u1 in range(v):
                adj[u1] |= (1 << v); adj[v] |= (1 << u1)
                dfs(v + 1, cur_e + 1)
                adj[u1] ^= (1 << v); adj[v] ^= (1 << u1)
        # Option 3: 0 earlier neighbors
        if cur_e + 2 * (h - v - 1) > best:
            dfs(v + 1, cur_e)

    dfs(2, 1)
    return best


def main() -> None:
    workdir = Path("/tmp/sat_g_table")
    workdir.mkdir(parents=True, exist_ok=True)

    max_h = int(sys.argv[1]) if len(sys.argv) > 1 else 16
    timeout_per_h = int(sys.argv[2]) if len(sys.argv) > 2 else 180

    results: dict = {"table": [], "validation": {}}

    # 1. Compute exact g(h) for h = 3..max_h
    prev_g = 1
    for h in range(3, max_h + 1):
        # Lower bound: g(h) >= prev_g + 1 (just attach a leaf!)
        k = prev_g + 1
        best_edges = None
        proved_opt = False
        lrat_ok = False
        sat_info = None
        unsat_info = None

        while k <= 2 * h - 3:
            res = solve_decision(h, k, workdir, encoder="primary", verify_lrat=True,
                                 timeout_per_call=timeout_per_h, total_timeout=timeout_per_h)
            if res["status"] == "SAT":
                best_edges = res["edges"]
                sat_info = {x: res[x] for x in ("iters", "blocks", "elapsed")}
                k += 1
            elif res["status"] == "UNSAT":
                proved_opt = True
                lrat_ok = res["lrat_verified"]
                unsat_info = res
                break
            else:
                unsat_info = res
                break

        g_val = k - 1 if best_edges is not None else prev_g + 1
        if g_val == 2 * h - 3:
            proved_opt = True
        prev_g = g_val
        row = {
            "h": h,
            "g_h": g_val,
            "proved_optimal": proved_opt,
            "lrat_verified": lrat_ok,
            "cactus_ratio": round(g_val / (h - 1), 6),
            "cactus_fraction": f"{g_val}/{h - 1}",
            "sat_info": sat_info,
            "unsat_info": unsat_info,
            "witness_edges": best_edges,
        }
        results["table"].append(row)
        print(json.dumps({x: row[x] for x in ("h", "g_h", "proved_optimal", "lrat_verified", "cactus_fraction", "cactus_ratio", "unsat_info")}), flush=True)

        # Cross-check h <= 8 against pure-Python enumerator
        if h <= 8:
            g_enum = exact_enum_small(h)
            assert g_enum == g_val, f"Enum mismatch at h={h}: enum={g_enum} vs sat={g_val}"
            results["validation"][f"enum_h{h}"] = g_enum

        # Cross-check h <= 11 against second independent SAT encoder
        if h <= 11 and proved_opt:
            r_sat2 = solve_decision(h, g_val, workdir, encoder="secondary", verify_lrat=False, timeout_per_call=60, total_timeout=120)
            r_unsat2 = solve_decision(h, g_val + 1, workdir, encoder="secondary", verify_lrat=False, timeout_per_call=60, total_timeout=120)
            assert r_sat2["status"] == "SAT" and r_unsat2["status"] == "UNSAT", f"Secondary encoder mismatch at h={h}"
            results["validation"][f"secondary_encoder_h{h}"] = "MATCH"

    out_path = Path("/mnt/c/Users/owner/ARL/sat_exact_g_table_results.json")
    out_path.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print(f"\nSaved -> {out_path}", flush=True)


if __name__ == "__main__":
    main()
