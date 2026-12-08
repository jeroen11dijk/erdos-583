# Erdős #583 — Gallai's path decomposition conjecture

Every connected graph on n vertices splits into at most ⌈n/2⌉ edge-disjoint paths.
Stronger form (Bonamy–Perrett): ⌊n/2⌋, unless the graph is an odd semi-clique
(K_{2k+1} minus at most k−1 edges).

Explainer (private artifact): https://claude.ai/artifact/TcxMuaFmGy6zbG8MLgRg4n

## Files
- `gallai.py` — search for path decompositions, independent certificate checker, drivers.
- `gallery_data.py` → `gallery.json` — exact path numbers + decompositions for n ≤ 6 and the n = 7 extremal graphs.
- `explainer.html` — the explainer page (published with `gallery.json`).
- `results-n9.txt` — full n = 9 run output.

## Run (needs nauty: `nix shell nixpkgs#nauty`)
    geng -cq 7 | python3 gallai.py exact      # exact p(G), slow beyond n = 8
    python3 gallai.py run 9 --jobs 16         # verify stronger form for every graph

## Results so far (2026-11-22)
| n | connected graphs | result | time |
|---|---|---|---|
| ≤ 8 | 12,113 | exact p(G) reproduces erdosproblemaday report/583: only 7 graphs exceed ⌊n/2⌋, all semi-cliques | 275 s exact for n = 8, 5 s verify |
| 9 | 261,080 | all pass; exactly 9 need 5 paths, all semi-cliques (K9 minus ≤ 3 edges) | 693 s Python / 2 s Rust, 16 cores |
| 10 | 11,716,571 | all pass with ≤ 5 paths (Gallai = stronger form for even n) | 4 min 48 s Rust, 16 cores (0.35 ms CPU/graph) |
| 11 | 1,006,700,565 | all pass; exactly 20 need 6 paths, all semi-cliques (K11 minus ≤ 4 edges: 1+1+2+5+11 = 20) | 1 h 30 min Rust v2, 16 cores (2026-11-22) |
| 12, Eulerian | 226,326,795 | all pass with ≤ 6 paths | `rs/run-euler.sh 12` |
| 13, Eulerian | 34,214,478,949 | all pass; exactly 4 need 7 paths: K13 and K13 minus a C3, C4 or C5 (the only Eulerian graphs K13 minus ≤ 5 edges) | `rs/run-euler.sh 13`, 4,096 slices, finished 2026-12-02 |

Near-cliques beyond n = 11 (`rs/results/nearclique2/`, `geng -q n j:j | complg -q | gallai verify`):
all 371,092 graphs K_n minus j edges pass for n = 13–22 (odd n: j = k … k+3, i.e. 0–3 spare edges;
even n: j ≤ 4). Solver now uses 256-bit edge masks (n ≤ 22), lazy path generation (the eager
version used 11 GB and got OOM-killed on K13 − 6 edges) and the end-capacity rule. Run under
`systemd-run --user --scope -p MemoryMax=...`.

n = 11 details: greedy solved all but one graph (`J?aJA`r[~F_`, 25 edges, exhaustive search 3,480 nodes);
623,196 graphs beat counting, 62,822 undecided (beats proof hit the 200k-node cap). Records 3.8 GB in
`rs/results/n11/`.

Rust solver v2 (greedy random-walk construction first, exhaustive search only as fallback; never needed so
far): n = 10 rerun with all data, 28,290 graphs beat counting + 9 undecided (beats proof capped at 200k nodes).
n = 11 sample (16 of 4,096 slices, 2.92 M graphs): 54 s wall, 0.088 ms CPU/graph, all pass, 365 beats,
123 undecided → full n = 11 ≈ 25 core-hours ≈ 2 h on 16 cores, ~4 GB of records. Pinned: nauty 2.9.3.

Rust solver: `rs/` (`cargo build --release`, `./run.sh <n> [slices jobs first last]`, resumable, slice ranges
can be split across machines). Randomized restarts with doubling budget removed the heavy tail: max search
nodes 775 at n = 9, 3,750 at n = 10. Slow graphs logged in `rs/results/n*-slow.tsv`.

The site had verified n ≤ 8 and estimated n = 9 at 2–5 core-hours without running it.

## Next
- n = 10: 11,716,571 connected graphs. Per-graph cost went 0.47 ms (n = 8) → ~42 ms core-time (n = 9),
  so brute force in Python is weeks to months. Likely dominated by dense near-tight graphs (e.g. K10 minus
  a few edges must split into 5 Hamiltonian paths). Needs theory to shrink the search (minimal-counterexample
  structure: Lovász all-odd case, Pyber "every cycle has an odd vertex" — verify against papers), not just speed.
- Computation only rules out small counterexamples; it proves nothing about the general conjecture.
- Degree bound p ≥ ⌈Δ/2⌉ isn't in `lower_bound()` yet (only odd-vertex + edge count).
