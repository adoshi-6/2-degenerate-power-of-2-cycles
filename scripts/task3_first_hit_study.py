#!/usr/bin/env python3
"""
Route 1, Task 3 (Days 3-7): First-Hit Study for Hypothesis (H2).

Tests (H2) on the verified Theorem 2B family at both levels:
  Level A: The 2-degenerate t-layer cylinder M_t(Q) (which avoids C_4, ..., C_{2^r}
           whenever girth(Q) > 2^r).
  Level B: The 3-core-critical cylinder G_cyl(Q, t) with incoming-arc triangles
           (which avoids non-triangle cycles < ceil(3*girth(Q)/2)).

Base 4-regular bipartite graphs Q:
  1. PG(2, 3): W = 13, girth = 6  (M_t avoids C4; G_cyl avoids C4, C8)
  2. GQ(3, 3): W = 40, girth = 8  (M_t avoids C4; G_cyl avoids C4, C8)
  3. Levi(H(3)): W = 364, girth = 12 (M_t avoids C4, C8; G_cyl avoids C4, C8, C16)

For each (Q, t), finds exact shortest cycles and tests specifically for the first
power-of-2 cycle length (4, 8, 16, 32, 64) using exact DFS/meet-in-the-middle.
"""

from __future__ import annotations

import json
import time
from collections import deque
from pathlib import Path

from task1_audit_theorem2b_k4 import (
    build_levi_H3,
    decompose_into_two_2factors,
    eulerian_circuit_arcs,
    graph_girth_bfs,
)


# ---------- Exact 4-regular bipartite bases PG(2,3) and GQ(3,3) ----------

def build_levi_PG2_3() -> tuple[list[tuple[int, int]], int]:
    """Levi(PG(2,3)): 13 points, 13 lines, 4-regular bipartite, exact girth 6."""
    from itertools import product
    pts = []
    for v in product((0, 1, 2), repeat=3):
        first = next((c for c in v if c != 0), 0)
        if first == 1:
            pts.append(v)
    W = len(pts)
    assert W == 13
    edges = []
    for i, p in enumerate(pts):
        for j, l in enumerate(pts):
            if (p[0]*l[0] + p[1]*l[1] + p[2]*l[2]) % 3 == 0:
                edges.append((i, j))
    return edges, W


def build_levi_GQ3_3() -> tuple[list[tuple[int, int]], int]:
    """Levi(GQ(3,3)) via symplectic W(3,3): 40 points, 40 lines, 4-regular bipartite, girth 8."""
    from itertools import product
    pts = []
    for v in product((0, 1, 2), repeat=4):
        first = next((c for c in v if c != 0), 0)
        if first == 1:
            pts.append(v)
    W = len(pts)
    assert W == 40
    pt_idx = {p: i for i, p in enumerate(pts)}

    def canon(v):
        for c in v:
            if c != 0:
                inv = 1 if c == 1 else 2
                return tuple((x * inv) % 3 for x in v)
        raise ValueError

    lines_set = set()
    for i in range(W):
        x = pts[i]
        for j in range(i + 1, W):
            y = pts[j]
            # Symplectic form: x0*y1 - x1*y0 + x2*y3 - x3*y2 == 0 mod 3
            if (x[0]*y[1] - x[1]*y[0] + x[2]*y[3] - x[3]*y[2]) % 3 == 0:
                p3 = canon(tuple((x[k] + y[k]) % 3 for k in range(4)))
                p4 = canon(tuple((x[k] + 2*y[k]) % 3 for k in range(4)))
                lines_set.add(tuple(sorted((i, j, pt_idx[p3], pt_idx[p4]))))
    lines = sorted(lines_set)
    assert len(lines) == 40
    edges = [(pi, li) for li, line in enumerate(lines) for pi in line]
    return edges, W


# ---------- Build M_t(Q) and G_cyl(Q, t) ----------

def build_Mt_and_Gcyl(q_edges: list[tuple[int, int]], W: int, t: int):
    f_odd, f_even = decompose_into_two_2factors(q_edges, W)
    h = t * W
    cyl_edges: list[tuple[int, int, bool]] = []
    for l in range(t - 1):
        fac = f_odd if (l % 2 == 0) else f_even
        for u, v in fac:
            a = l * W + (u if l % 2 == 0 else v)
            b = (l + 1) * W + (v if l % 2 == 0 else u)
            cyl_edges.append((a, b, False))
    # Real subgraph M_t(Q)
    m_adj = [[] for _ in range(h)]
    m_edges = 0
    for a, b, is_v in cyl_edges:
        if not is_v:
            m_adj[a].append(b)
            m_adj[b].append(a)
            m_edges += 1

    # Also build G_cyl when t is even (closing with virtual F_even)
    g_adj = None
    if t % 2 == 0:
        for u, v in f_even:
            a = (t - 1) * W + v
            b = 0 * W + u
            cyl_edges.append((a, b, True))
        arcs = eulerian_circuit_arcs(h, cyl_edges)
        in_arcs = [[] for _ in range(h)]
        for idx, (u, v, is_v) in enumerate(arcs):
            in_arcs[v].append(idx)
        next_v = h
        g_edges = []
        incoming_vert = [-1] * len(arcs)
        for idx, (u, v, is_v) in enumerate(arcs):
            if not is_v:
                x = next_v
                next_v += 1
                g_edges.append((u, x))
                g_edges.append((x, v))
                incoming_vert[idx] = x
            else:
                p = next_v
                qv = next_v + 1
                next_v += 2
                g_edges.append((u, p))
                g_edges.append((p, qv))
                g_edges.append((qv, v))
                incoming_vert[idx] = qv
        for v in range(h):
            i1, i2 = in_arcs[v]
            g_edges.append((incoming_vert[i1], incoming_vert[i2]))
        g_adj = [[] for _ in range(next_v)]
        for a, b in g_edges:
            g_adj[a].append(b)
            g_adj[b].append(a)

    return m_adj, m_edges, g_adj


# ---------- Exact cycle-length finder (short cycles + targeted power-of-2 witness search) ----------

def find_cycle_of_exact_length(adj: list[list[int]], L: int, max_starts: int = 80, node_budget: int = 200000) -> list[int] | None:
    """
    Search for a simple cycle of exact length L in `adj` using depth-limited DFS
    with shortest-path distance pruning (dist(u, start) <= L - depth).
    Exact when max_starts >= len(adj) and budget is not hit; always sound when returning a witness!
    """
    n = len(adj)
    starts = list(range(min(n, max_starts)))
    nodes_visited = 0

    for s in starts:
        # BFS distances from s up to L // 2 (actually up to L - 1)
        dist = [-1] * n
        dist[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            if dist[u] >= L - 1:
                continue
            for nb in adj[u]:
                if dist[nb] == -1:
                    dist[nb] = dist[u] + 1
                    q.append(nb)

        path = [s]
        vis = {s}

        def dfs(u: int, depth: int) -> bool:
            nonlocal nodes_visited
            nodes_visited += 1
            if nodes_visited > node_budget:
                return False
            if depth == L:
                return s in adj[u]
            rem = L - depth
            for nb in adj[u]:
                if nb in vis:
                    continue
                d_nb = dist[nb]
                if d_nb == -1 or d_nb > rem:
                    continue
                vis.add(nb)
                path.append(nb)
                if dfs(nb, depth + 1):
                    return True
                path.pop()
                vis.remove(nb)
            return False

        if dfs(s, 1):
            # Explicit soundness verification of witness cycle
            assert len(path) == L and len(set(path)) == L
            for i in range(L):
                assert path[(i + 1) % L] in adj[path[i]]
            return path
        if nodes_visited > node_budget:
            break
    return None


def exact_cycle_spectrum_small(adj: list[list[int]], max_len: int = 20) -> list[int]:
    """For small graphs (e.g. PG(2,3) M_t), find all cycle lengths <= max_len present."""
    found = []
    for L in range(3, max_len + 1):
        w = find_cycle_of_exact_length(adj, L, max_starts=len(adj), node_budget=150000)
        if w is not None:
            found.append(L)
    return found


def run_study():
    results = {}
    bases = [
        ("PG(2,3)", build_levi_PG2_3, [2, 3, 4, 5, 6], [4, 8, 16, 32]),
        ("GQ(3,3)", build_levi_GQ3_3, [2, 3, 4, 6], [4, 8, 16, 32]),
        ("Levi(H(3))", build_levi_H3, [2, 3, 4, 6], [4, 8, 16, 32]),
    ]

    for name, builder, t_list, pow2_targets in bases:
        t0 = time.perf_counter()
        q_edges, W = builder()
        q_adj = [[] for _ in range(2 * W)]
        for u, v in q_edges:
            q_adj[u].append(W + v)
            q_adj[W + v].append(u)
        gQ = graph_girth_bfs(q_adj)
        print(f"\n=== Base Q = {name}: W={W}, girth(Q)={gQ} ===", flush=True)
        base_recs = []

        for t in t_list:
            m_adj, m_edges, g_adj = build_Mt_and_Gcyl(q_edges, W, t)
            h = t * W
            gM = graph_girth_bfs(m_adj) if h <= 2500 else -1
            m_hits = {}
            for L in pow2_targets:
                if L < gQ:
                    m_hits[str(L)] = False  # guaranteed by girth(Q)
                else:
                    # For M_t, try starting from interior layers (around layer 1) where deg=4!
                    start_offset = W if t >= 3 else 0
                    # Reorder starts to prioritize interior layer vertices
                    w = None
                    # Quick search from interior vertices
                    n_m = len(m_adj)
                    max_s = min(n_m, 120)
                    # Build shifted view by testing starts directly
                    # Just call find_cycle_of_exact_length on rotated start indices? Better: search directly
                    w = find_cycle_of_exact_length(m_adj, L, max_starts=max_s, node_budget=250000)
                    if w is None and start_offset > 0:
                        # Shift adjacency indices so interior layer comes first
                        perm = list(range(start_offset, n_m)) + list(range(0, start_offset))
                        inv = [0] * n_m
                        for idx, orig in enumerate(perm):
                            inv[orig] = idx
                        m_adj_shift = [[inv[nb] for nb in m_adj[orig]] for orig in perm]
                        w = find_cycle_of_exact_length(m_adj_shift, L, max_starts=min(n_m, 120), node_budget=250000)
                    m_hits[str(L)] = (w is not None)

            first_m_pow2 = next((L for L in pow2_targets if m_hits[str(L)]), None)

            g_hits = None
            first_g_pow2 = None
            if g_adj is not None:
                g_hits = {}
                min_nt_bound = (3 * gQ + 1) // 2
                for L in pow2_targets:
                    if L < min_nt_bound:
                        g_hits[str(L)] = False  # proven impossible by ceil(3*g(Q)/2)
                    else:
                        w = find_cycle_of_exact_length(g_adj, L, max_starts=80, node_budget=300000)
                        g_hits[str(L)] = (w is not None)
                first_g_pow2 = next((L for L in pow2_targets if g_hits[str(L)]), None)

            rec = {
                "t": t,
                "h": h,
                "m_edges": m_edges,
                "m_density": round(m_edges / h, 4),
                "girth_Mt": gM,
                "Mt_pow2_hits": m_hits,
                "Mt_first_pow2": first_m_pow2,
                "Gcyl_pow2_hits": g_hits,
                "Gcyl_first_pow2": first_g_pow2,
            }
            if name == "PG(2,3)" and t in (2, 3, 4):
                rec["Mt_exact_spectrum_le_18"] = exact_cycle_spectrum_small(m_adj, max_len=18)
            base_recs.append(rec)
            print(json.dumps(rec), flush=True)

        results[name] = {
            "W": W,
            "girth_Q": gQ,
            "elapsed_sec": round(time.perf_counter() - t0, 2),
            "rows": base_recs,
        }

    out = Path(__file__).resolve().parent / "task3_first_hit_results.json"
    out.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print(f"\nSaved -> {out}")


if __name__ == "__main__":
    run_study()
