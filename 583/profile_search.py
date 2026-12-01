"""Time the verify search per graph to see which graphs are expensive.

    python3 profile.py 9 16      # profile a quarter of n=9 on 16 processes
Writes profile-n<N>.tsv: g6, m, max degree, odd vertices, E-subgraph forest?, seconds.
"""
import subprocess
import sys
import time
from multiprocessing import Pool

from filters import e_subgraph_is_forest
from gallai import Graph, is_odd_semi_clique, parse_g6


def run(args):
    n, res, mod = args
    out = []
    lines = subprocess.run(["geng", "-cq", str(n), f"{res}/{mod}"],
                           capture_output=True, text=True, check=True).stdout.split()
    for g6 in lines:
        nn, edges = parse_g6(g6)
        deg = [0] * nn
        for a, b in edges:
            deg[a] += 1
            deg[b] += 1
        limit = (nn + 1) // 2 if is_odd_semi_clique(nn, len(edges)) else nn // 2
        t = time.perf_counter()
        ok = Graph(nn, edges).decompose(limit) is not None
        dt = time.perf_counter() - t
        out.append((g6, len(edges), max(deg), sum(d & 1 for d in deg),
                    int(e_subgraph_is_forest(nn, edges, deg)), dt, ok))
    return out


if __name__ == "__main__":
    n, jobs = int(sys.argv[1]), int(sys.argv[2])
    mod = jobs * 4 * 4          # profile 1/4 of the graphs: slices 0..jobs*4-1 of mod
    with Pool(jobs) as pool:
        rows = [r for part in pool.imap_unordered(run, [(n, r, mod) for r in range(0, mod, 4)])
                for r in part]
    with open(f"profile-n{n}.tsv", "w") as f:
        f.write("g6\tm\tmaxdeg\todd\tforest\tseconds\tok\n")
        for r in rows:
            f.write("\t".join(map(str, r)) + "\n")
    rows.sort(key=lambda r: -r[5])
    total = sum(r[5] for r in rows)
    print(f"{len(rows)} graphs, {total:.0f} core-seconds")
    for share in (0.001, 0.01, 0.1):
        k = max(1, int(len(rows) * share))
        print(f"  slowest {share:.1%} ({k} graphs) take {100*sum(r[5] for r in rows[:k])/total:.0f}% of time")
    print("slowest 15:")
    for r in rows[:15]:
        print("  ", *r)
