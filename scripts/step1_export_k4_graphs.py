#!/usr/bin/env python3
"""Export exact G_2 and G_4 edge lists from task1_audit_theorem2b_k4 for exhaustive C++ per-edge peeling."""

from pathlib import Path
from task1_audit_theorem2b_k4 import (
    build_levi_H3,
    decompose_into_two_2factors,
    eulerian_circuit_arcs,
    build_cubic_closure_R,
)


def export_gt(q_edges, W: int, t: int, out_path: Path) -> None:
    f_odd, f_even = decompose_into_two_2factors(q_edges, W)
    h = t * W
    cyl_edges = []
    for l in range(t - 1):
        fac = f_odd if (l % 2 == 0) else f_even
        for u, v in fac:
            a = l * W + (u if l % 2 == 0 else v)
            b = (l + 1) * W + (v if l % 2 == 0 else u)
            cyl_edges.append((a, b, False))
    for u, v in f_even:
        cyl_edges.append(((t - 1) * W + v, u, True))

    arcs = eulerian_circuit_arcs(h, cyl_edges)
    in_arcs = [[] for _ in range(h)]
    for idx, (u, v, is_v) in enumerate(arcs):
        in_arcs[v].append(idx)

    next_v = h
    g_edges = []
    incoming_vert = [-1] * len(arcs)
    p_verts = []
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
            p_verts.append(p)
    for v in range(h):
        i1, i2 = in_arcs[v]
        g_edges.append((incoming_vert[i1], incoming_vert[i2]))

    r_n, r_edges, r_attach, _ = build_cubic_closure_R(len(p_verts))
    r_offset = next_v
    next_v += r_n
    for a, b in r_edges:
        g_edges.append((r_offset + a, r_offset + b))
    for p, r_a in zip(p_verts, r_attach):
        g_edges.append((p, r_offset + r_a))

    n = next_v
    m = len(g_edges)
    with out_path.open("w", encoding="ascii", newline="\n") as f:
        f.write(f"{n} {m}\n")
        for a, b in g_edges:
            f.write(f"{a} {b}\n")
    print(f"Exported t={t}: n={n}, m={m} -> {out_path}")


if __name__ == "__main__":
    q_edges, W = build_levi_H3()
    import sys
    scratch = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(".")
    export_gt(q_edges, W, 2, scratch / "g2_k4.edges")
    export_gt(q_edges, W, 4, scratch / "g4_k4.edges")
