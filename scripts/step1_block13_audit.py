#!/usr/bin/env python3
"""
Step 1.2: Reproducible Exact Audit of the 13-Vertex, 19-Edge Power-of-2-Cycle-Free 2-Degenerate Block.
"""

from __future__ import annotations

import json
from collections import Counter
from pathlib import Path


EDGES = [
    (0, 1), (0, 3), (0, 6), (0, 10),
    (1, 4), (1, 6), (1, 7),
    (2, 3), (2, 4),
    (3, 10), (4, 11),
    (5, 7), (5, 8), (5, 9),
    (6, 9), (6, 12),
    (7, 8), (8, 12),
    (10, 11),
]
H = 13


def main() -> None:
    adj = [sorted(v for a, b in EDGES for v in ([b] if a == u else ([a] if b == u else []))) for u in range(H)]
    degs = [len(nb) for nb in adj]
    assert len(EDGES) == 19
    assert sorted(degs) == [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4]

    # 1. Exact 2-degeneracy elimination order
    rem = set(range(H))
    elim_order = []
    while rem:
        low = sorted(v for v in rem if sum(1 for nb in adj[v] if nb in rem) <= 2)
        assert low, "Not 2-degenerate!"
        v = low[0]
        nbrs_rem = sorted(nb for nb in adj[v] if nb in rem)
        elim_order.append({"vertex": v, "remaining_neighbors": nbrs_rem})
        rem.remove(v)

    # 2. Exact simple cycle count by length (exhaustive DFS)
    cyc_counts: Counter[int] = Counter()

    def dfs(start: int, u: int, vis: set[int], depth: int) -> None:
        for nb in adj[u]:
            if nb == start and depth >= 3:
                cyc_counts[depth] += 1
            elif nb > start and nb not in vis:
                vis.add(nb)
                dfs(start, nb, vis, depth + 1)
                vis.remove(nb)

    for s in range(H):
        dfs(s, s, {s}, 1)

    exact_cycles = {str(k): v // 2 for k, v in sorted(cyc_counts.items())}
    assert "4" not in exact_cycles and "8" not in exact_cycles

    # 3. Verify 2-connectivity (deleting any single vertex leaves graph connected)
    for skip in range(H):
        start = 0 if skip != 0 else 1
        seen = {start}
        stack = [start]
        while stack:
            u = stack.pop()
            for nb in adj[u]:
                if nb != skip and nb not in seen:
                    seen.add(nb)
                    stack.append(nb)
        assert len(seen) == H - 1, f"Cut vertex found: {skip}"

    out = {
        "h": H,
        "edges_count": len(EDGES),
        "density_E_over_h": round(len(EDGES) / H, 6),
        "block_cactus_density_E_over_h_minus_1": "19/12",
        "block_cactus_density_float": round(len(EDGES) / (H - 1), 6),
        "degree_sequence": sorted(degs),
        "two_connected": True,
        "two_degenerate": True,
        "power_of_2_cycles_present": [],
        "exact_simple_cycle_counts": exact_cycles,
        "edges": EDGES,
        "elimination_order": elim_order,
    }
    out_path = Path(__file__).resolve().parent / "step1_block13_audit.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(json.dumps({k: v for k, v in out.items() if k != "elimination_order"}, indent=2))


if __name__ == "__main__":
    main()
