#!/usr/bin/env python3
"""
Route 1, Task 4B (Days 7-9): Adversarial Density Search Past h = 70 (Hypothesis H1).

1. Non-abelian permutation lifts of simple 2-degenerate base graphs D on b vertices
   (m-fold random permutation lifts -> h = b*m in [75, 160], density = |E(D)|/b in
   [1.50, 1.75]), avoiding the abelian commutator trap of Z_m lifts.
2. Exact 2-degenerate block search at h = 14..19 using hill-climbing + restarts,
   testing whether any 100% power-of-2-cycle-free 2-degenerate block beats the
   19/12 (~1.5833) block-cactus ratio |E|/(h-1).
"""

from __future__ import annotations

import json
import random
import time
from collections import deque
from pathlib import Path

from task4_voltage_lift_search import has_cycle_of_length_from_starts, verify_2_degenerate


def build_perm_lift(b: int, base_edges: list[tuple[int, int]], perms: list[list[int]], m: int) -> list[list[int]]:
    """Build m-fold permutation lift of simple base graph (b vertices, base_edges)."""
    n = b * m
    adj = [[] for _ in range(n)]
    for (u, v), perm in zip(base_edges, perms):
        for g in range(m):
            a = g * b + u
            c = perm[g] * b + v
            adj[a].append(c)
            adj[c].append(a)
    return adj


def random_simple_2deg_base(b: int, e_target: int, rng: random.Random) -> list[tuple[int, int]]:
    """Build a simple 2-degenerate graph on b vertices with e_target <= 2b - 3 edges."""
    assert e_target <= 2 * b - 3
    # Start with K3 on (0, 1, 2), then add vertices 3..b-1 each with 1 or 2 edges to earlier vertices
    edges = [(0, 1), (1, 2), (0, 2)]
    rem = e_target - 3
    # Vertices 3..b-1: need rem edges total, each vertex gets 1 or 2 edges (max 2*(b-3))
    extra_slots = rem - (b - 3)  # number of vertices getting 2 edges instead of 1
    degs = [2] * extra_slots + [1] * ((b - 3) - extra_slots)
    rng.shuffle(degs)
    for idx, v in enumerate(range(3, b)):
        k = degs[idx]
        nbrs = rng.sample(range(v), k)
        for u in nbrs:
            edges.append((u, v))
    return edges


def search_nonabelian_lifts(seed: int = 777) -> list[dict]:
    rng = random.Random(seed)
    # Note: for a simple 2-degenerate base on b vertices, max edges = 2b - 3:
    # b=10, e=16 -> density 1.60; b=10, e=17 -> 1.70; b=12, e=19 -> 1.5833; b=12, e=20 -> 1.6667
    # b=15, e=24 -> 1.60; b=15, e=26 -> 1.7333
    configs = [
        (10, 15, 8, 250),   # density 1.5000, h = 80
        (10, 16, 8, 300),   # density 1.6000, h = 80
        (10, 17, 8, 300),   # density 1.7000, h = 80
        (12, 19, 8, 300),   # density 1.5833, h = 96
        (12, 20, 8, 300),   # density 1.6667, h = 96
        (15, 24, 7, 250),   # density 1.6000, h = 105
        (15, 25, 7, 250),   # density 1.6667, h = 105
    ]
    rows = []
    for b, e_base, m, trials in configs:
        h = b * m
        dens = round(e_base / b, 4)
        max_p2 = 1
        while max_p2 * 2 <= h:
            max_p2 *= 2
        hit_hist: dict[int, int] = {}
        best_first_hit = 0
        passed = 0

        for _ in range(trials):
            base_edges = random_simple_2deg_base(b, e_base, rng)
            perms = []
            for _ in base_edges:
                p = list(range(m))
                rng.shuffle(p)
                perms.append(p)
            adj = build_perm_lift(b, base_edges, perms, m)
            # Check power-of-2 cycles from a sample of 25 starts (fast screen; if free, check ALL h starts!)
            sample_starts = list(range(min(h, 25)))
            first_hit = None
            L = 4
            while L <= max_p2:
                res = has_cycle_of_length_from_starts(adj, L, sample_starts, node_budget=40000)
                if res is True:
                    first_hit = L
                    break
                L *= 2
            if first_hit is None:
                # Full check across ALL h vertices!
                all_starts = list(range(h))
                L = 4
                while L <= max_p2:
                    res = has_cycle_of_length_from_starts(adj, L, all_starts, node_budget=250000)
                    if res is True:
                        first_hit = L
                        break
                    L *= 2
            if first_hit is None:
                assert verify_2_degenerate(adj)
                passed += 1
                best_first_hit = max_p2 * 2
            else:
                hit_hist[first_hit] = hit_hist.get(first_hit, 0) + 1
                if first_hit > best_first_hit:
                    best_first_hit = first_hit

        row = {
            "b": b,
            "e_base": e_base,
            "m": m,
            "h": h,
            "density": dens,
            "max_pow2": max_p2,
            "trials": trials,
            "passed_pow2_free": passed,
            "best_first_hit": best_first_hit,
            "hit_histogram": {str(k): hit_hist[k] for k in sorted(hit_hist)},
        }
        rows.append(row)
        print(json.dumps(row), flush=True)
    return rows


def search_denser_blocks(seed: int = 2026) -> list[dict]:
    """
    Search for 100% power-of-2-cycle-free 2-degenerate blocks on h = 14..19
    with cactus ratio |E|/(h-1) > 19/12 (1.58333...).
    Uses greedy 2-degenerate construction with exact incremental C4/C8/C16 check.
    """
    rng = random.Random(seed)
    rows = []
    for h in [14, 15, 16, 17, 18, 19]:
        best_e = 0
        best_edges = None
        for _ in range(400):
            # Build incrementally: start with K3, add vertex v with 2 edges (or 1 if no valid 2-edge pair)
            adj = [[] for _ in range(h)]
            edges = [(0, 1), (1, 2), (0, 2)]
            for a, b in edges:
                adj[a].append(b)
                adj[b].append(a)
            for v in range(3, h):
                # Try pairs (u1, u2) in random order
                pairs = [(u1, u2) for u1 in range(v) for u2 in range(u1 + 1, v)]
                rng.shuffle(pairs)
                placed = False
                for u1, u2 in pairs[:40]:
                    adj[v].extend([u1, u2])
                    adj[u1].append(v)
                    adj[u2].append(v)
                    # Check if any C4, C8, C16 passes through v!
                    bad = False
                    for L in (4, 8, 16):
                        if L <= v + 1:
                            if has_cycle_of_length_from_starts(adj, L, [v], node_budget=50000) is True:
                                bad = True
                                break
                    if not bad:
                        edges.append((u1, v))
                        edges.append((u2, v))
                        placed = True
                        break
                    adj[v].clear()
                    adj[u1].pop()
                    adj[u2].pop()
                if not placed:
                    u1 = rng.randrange(v)
                    adj[v].append(u1)
                    adj[u1].append(v)
                    edges.append((u1, v))
            if len(edges) > best_e:
                # Exact full verification over all vertices and all L in {4, 8, 16}
                ok = True
                for L in (4, 8, 16):
                    if L <= h:
                        if has_cycle_of_length_from_starts(adj, L, list(range(h)), node_budget=300000) is not False:
                            ok = False
                            break
                if ok and verify_2_degenerate(adj):
                    best_e = len(edges)
                    best_edges = list(edges)
        ratio = round(best_e / (h - 1), 4)
        row = {
            "h": h,
            "best_edges": best_e,
            "density_E_over_h": round(best_e / h, 4),
            "cactus_ratio_E_over_h_minus_1": ratio,
            "beats_19_over_12": best_e * 12 > 19 * (h - 1),
            "edges": best_edges,
        }
        rows.append(row)
        print(json.dumps({k: v for k, v in row.items() if k != "edges"}), flush=True)
    return rows


def main():
    t0 = time.perf_counter()
    print("=== Part 1: Non-Abelian Permutation Lifts (h = 80..105) ===", flush=True)
    lift_rows = search_nonabelian_lifts()
    print("\n=== Part 2: 2-Degenerate Block Search (h = 14..19, benchmark 19/12 = 1.5833) ===", flush=True)
    block_rows = search_denser_blocks()
    elapsed = round(time.perf_counter() - t0, 2)
    out = {
        "elapsed_sec": elapsed,
        "nonabelian_lifts": lift_rows,
        "denser_blocks": block_rows,
    }
    out_path = Path(__file__).resolve().parent / "task4b_adversarial_density_results.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"\nDone in {elapsed}s -> {out_path}")


if __name__ == "__main__":
    main()
