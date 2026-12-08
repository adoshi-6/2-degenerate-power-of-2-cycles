# 2-Degenerate Graphs Without Power-of-2 Cycles: Constructions, Barriers, and Data

**Status: Exploratory / work in progress.** None of the constructions or claims in this repository have yet been externally audited or peer-reviewed. Each artifact is tagged below as `verified for all edges`, `verified`, `argued`, or `observed`.

Companion verification scripts and data for the draft note *"How Dense Can a 2-Degenerate Graph Be Without a Power-of-2 Cycle? Constructions, Barriers, and Data"* (Aryan Doshi, December 2026).

## Contents

- `scripts/step1_block13_audit.py` + `scripts/step1_block13_audit.json` (`verified` for $B_{13}$; `observed` as best found):
  Exact audit of the 13-vertex, 19-edge planar 2-degenerate block $B_{13}$ (exact simple cycle counts `{3: 3, 5: 6, 6: 10, 7: 4, 9: 4, 10: 8, 11: 4}`, zero $C_4, C_8$, explicit 2-degeneracy elimination order, block-cactus density $19/12 \approx 1.5833$). Best construction found by heuristic search; no novelty claim is made beyond searched literature.
- `scripts/task1_audit_theorem2b_k4.py` + `scripts/task1_theorem2b_k4_audit.json` (`verified` for cylinder/block cycle bounds and counts; `argued` for crossing-$R$ $C_{16}$-freeness):
  Constructs $\operatorname{Levi}(H(3))$ ($W = 364$, girth $12$) and the $K = 4$ finite-list barrier graphs $G_2$ ($n = 265{,}720, m = 398{,}944$) and $G_4$ ($n = 267{,}904, m = 402{,}584$), verifying constant excess $|L| - 2h = 263{,}536$ (ratio $|L|/h \to 2$ as $t \to \infty$; $|L|/h \approx 183$ at $t = 4$), exact shortest non-triangle cycle $20 > 16$ in $G_{\mathrm{cyl}}$ ($t = 4$), and exact shortest non-triangle cycle $18 > 16$ per closure block.
- `scripts/step1_export_k4_graphs.py`, `scripts/step1_peel_all.cpp`, `scripts/step1_k4_exhaustive_criticality.json` (`verified for all edges`):
  The generated edge files `g2_k4.edges` and `g4_k4.edges` are too large to store in Git; `step1_export_k4_graphs.py` regenerates them deterministically, and their exact SHA-256 hashes are pinned below. `step1_peel_all.cpp` runs an OpenMP C++ exhaustive per-edge 3-core peeler across all $801{,}528$ edges ($0$ failures), validated against positive control $G_6$ and negative controls $K_5$, two $K_4$s joined by an edge, and a 78-vertex $\mathrm{PG}(2,3)$ family member plus one extra chord between two degree-3 vertices.
  Pinned generated edge-file SHA-256 hashes:
  - `g2_k4.edges`: `b0a1b2c62c8dc6361e52baa21b2859882d59b68e2fbf760a7c71371a45b5dbaf`
  - `g4_k4.edges`: `dea89c77b55270722d81254074be5285435f02c8330aa4a70305fea16c9b1f13`
- `scripts/task3_first_hit_study.py` + `scripts/task3_first_hit_results.json` (`observed` / `verified` witnesses):
  First-hit cycle study across $\mathrm{PG}(2,3)$, $\mathrm{GQ}(3,3)$, and $\operatorname{Levi}(H(3))$ at both $M_t(Q)$ and $G_{\mathrm{cyl}}$ levels.
- `scripts/sat_inc_g_table.cpp`, `scripts/sat_direct_c8.cpp`, `scripts/sat_exact_g_table.py`, `scripts/sat_exact_g_table_results.json`, `scripts/sat_literature_check.md` (`verified (LRAT)` for $g(3..11)$; `verified` for $B_{18}$; `observed` for $h = 19..31$):
  Incremental C++ CaDiCaL + LRAT exact optimality solver (`libcadical-dev`) proving $g(3..11) = 3, 4, 6, 7, 9, 11, 12, 14, 15$ (independently verified by `lrat-check`, plus exhaustive enumeration and a second encoder for $h \le 8$) and discovering the planar 18-vertex, 27-edge block $B_{18}$ (max cycle length 15, block-cactus density $27/17 \approx 1.5882$, best construction found).
- `scripts/task4_voltage_lift_search.py`, `scripts/task4b_adversarial_density_search.py`, and corresponding JSON outputs (`observed`, weak search):
  Cyclic $\mathbb{Z}_m$-lift ($h = 75..115$), random permutation-lift ($h = 80..105$), and greedy block ($h = 14..19$) searches. These searches do not test whether the asymptotic supremum density lies below $2$.

## Quick Verification

```bash
cd scripts
sha256sum -c SHA256SUMS.txt
python3 step1_block13_audit.py
python3 task3_first_hit_study.py
g++ -O3 -fopenmp step1_peel_all.cpp -o peel_all
```

To regenerate `g2_k4.edges` and `g4_k4.edges` and run the full exhaustive 801,528-edge criticality check:

```bash
cd scripts
python3 step1_export_k4_graphs.py .
sha256sum g2_k4.edges g4_k4.edges
./peel_all g2_k4.edges
./peel_all g4_k4.edges
```
