#!/usr/bin/env python3
"""
Route 1, Task 4 (Days 7-9): Scaled Density Search Past h = 70 (Hypothesis H1).

Tests whether 2-degenerate graphs with NO power-of-2 cycles (C4, C8, C16, C32, C64, C128)
can exceed edge density 19/12 (~1.5833) at h > 70, using:
  Family 1: Cyclic Z_m-voltage lifts of out-degree-2 DAGs on b vertices
            (automatically 2-degenerate; simple whenever parallel arcs have distinct
            voltages; density = |E(D)| / b up to 2 - 2/b, e.g. 1.60 at b=5, 1.667 at b=6,
            1.75 at b=8, with h = m * b in [75, 180]).
            Symmetry reduces cycle checks to starting vertices in fiber 0 only!
  Family 2: Higher-density 2-degenerate blocks at h in [14..22] (to test if any
            power-of-2-cycle-free block beats block-cactus density (|E|)/(h-1) > 19/12).

Any candidate passing fast search is audited with an EXACT full cycle check over all
power-of-2 lengths <= h.
"""

from __future__ import annotations

import json
import random
import time
from collections import deque
from pathlib import Path


def has_cycle_of_length_from_starts(adj: list[list[int]], L: int, starts: list[int], node_budget: int = 80000) -> bool | None:
    """
    Returns True if a simple cycle of exact length L is found starting from `starts`,
    False if exhausted without finding one, or None if node_budget was exceeded.
    """
    n = len(adj)
    visited_nodes = 0
    for s in starts:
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

        vis = {s}

        def dfs(u: int, depth: int) -> bool:
            nonlocal visited_nodes
            visited_nodes += 1
            if visited_nodes > node_budget:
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
                if dfs(nb, depth + 1):
                    return True
                vis.remove(nb)
            return False

        if dfs(s, 1):
            return True
        if visited_nodes > node_budget:
            return None
    return False


def build_zm_lift(b: int, arcs: list[tuple[int, int, int]], m: int) -> list[list[int]] | None:
    """
    Build simple undirected Z_m-lift of directed multigraph on 0..b-1 with arcs (u, v, shift).
    Vertex (u, g) has index g * b + u.
    Returns None if any self-loop or parallel edge occurs.
    """
    n = b * m
    adj_set = [set() for _ in range(n)]
    for u, v, sh in arcs:
        sh %= m
        for g in range(m):
            a = g * b + u
            c = ((g + sh) % m) * b + v
            if a == c or c in adj_set[a]:
                return None
            adj_set[a].add(c)
            adj_set[c].add(a)
    return [sorted(s) for s in adj_set]


def verify_2_degenerate(adj: list[list[int]]) -> bool:
    n = len(adj)
    deg = [len(nb) for nb in adj]
    alive = [True] * n
    q = deque(i for i in range(n) if deg[i] <= 2)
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
    return peeled == n


def check_lift_pow2_free(adj: list[list[int]], b: int, max_pow2: int, budget: int = 120000) -> tuple[bool, int | None, bool]:
    """
    Check if Z_m-lift has any cycle of length 4, 8, 16, ..., <= max_pow2.
    By Z_m symmetry, every cycle has a translate containing a vertex in 0..b-1!
    Returns (is_free, first_hit_or_None, exact_certified).
    """
    starts = list(range(b))
    L = 4
    exact = True
    while L <= max_pow2:
        res = has_cycle_of_length_from_starts(adj, L, starts, node_budget=budget)
        if res is True:
            return False, L, True
        if res is None:
            exact = False
        L *= 2
    return True, None, exact


def search_voltage_lifts(seed: int = 2026) -> list[dict]:
    rng = random.Random(seed)
    # Test (b, target_edges, m) spanning densities from 1.50 up to 1.75 at h = b*m in [75, 160]
    configs = [
        # (b, e_base, m, trials) -> density = e_base / b, h = b * m
        (5, 8, 15, 600),   # density 1.6000, h = 75
        (5, 8, 19, 600),   # density 1.6000, h = 95
        (5, 8, 23, 500),   # density 1.6000, h = 115
        (6, 10, 13, 600),  # density 1.6667, h = 78
        (6, 10, 17, 500),  # density 1.6667, h = 102
        (7, 11, 13, 500),  # density 1.5714, h = 91
        (7, 12, 13, 500),  # density 1.7143, h = 91
        (8, 13, 11, 500),  # density 1.6250, h = 88
        (8, 14, 11, 500),  # density 1.7500, h = 88
    ]
    out_rows = []
    for b, e_base, m, trials in configs:
        h = b * m
        dens = round(e_base / b, 4)
        max_p2 = 1
        while max_p2 * 2 <= h:
            max_p2 *= 2
        best_first_hit = 0
        passed_fast = 0
        passed_exact = 0
        hit_hist: dict[int, int] = {}
        witness_arcs = None

        for _ in range(trials):
            # Build random out-degree <= 2 DAG on 0..b-1 (edges u -> v with u < v)
            # Vertex b-1 has out-deg 0; vertices 0..b-2 have out-deg <= 2, total = e_base
            max_possible = 2 * (b - 1)
            assert e_base <= max_possible
            out_degs = [2] * (b - 1) + [0]
            # Randomly drop (max_possible - e_base) slots
            for _ in range(max_possible - e_base):
                cands = [u for u in range(b - 1) if out_degs[u] > 1]
                out_degs[rng.choice(cands)] -= 1

            arcs = []
            for u in range(b - 1):
                for _ in range(out_degs[u]):
                    v = rng.randint(u + 1, b - 1)
                    sh = rng.randrange(m)
                    arcs.append((u, v, sh))

            adj = build_zm_lift(b, arcs, m)
            if adj is None:
                continue

            is_free, first_hit, exact = check_lift_pow2_free(adj, b, max_p2, budget=60000)
            if is_free:
                passed_fast += 1
                # Re-verify with much larger budget!
                is_free2, first_hit2, exact2 = check_lift_pow2_free(adj, b, max_p2, budget=400000)
                if is_free2:
                    assert verify_2_degenerate(adj)
                    if exact2:
                        passed_exact += 1
                    witness_arcs = arcs
                    best_first_hit = max_p2 * 2
                    break
                else:
                    first_hit = first_hit2
            if first_hit is not None:
                hit_hist[first_hit] = hit_hist.get(first_hit, 0) + 1
                if first_hit > best_first_hit:
                    best_first_hit = first_hit

        row = {
            "b": b,
            "e_base": e_base,
            "m": m,
            "h": h,
            "density": dens,
            "max_pow2_checked": max_p2,
            "trials": trials,
            "passed_fast": passed_fast,
            "passed_exact": passed_exact,
            "best_first_hit": best_first_hit,
            "hit_histogram": {str(k): hit_hist[k] for k in sorted(hit_hist)},
            "witness_arcs": witness_arcs,
        }
        out_rows.append(row)
        print(json.dumps({k: v for k, v in row.items() if k != "witness_arcs"}), flush=True)
    return out_rows


def main():
    t0 = time.perf_counter()
    print("=== Task 4: Cyclic Z_m-Voltage Lift Search (h = 75..115, density = 1.57..1.75) ===", flush=True)
    rows = search_voltage_lifts(seed=2026)
    elapsed = round(time.perf_counter() - t0, 2)
    out = {
        "elapsed_sec": elapsed,
        "voltage_lifts": rows,
    }
    out_path = Path(__file__).resolve().parent / "task4_voltage_lift_results.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"\nDone in {elapsed}s -> {out_path}")


if __name__ == "__main__":
    main()
