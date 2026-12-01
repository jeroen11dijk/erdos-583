"""Independent certificate check for hampath.sh (shares no code with the Rust solver).

Usage: python3 -I check_paths.py GRAPHS.g6 PATHS PROBE.tsv
For every graph (graph6 TAB label): the PATH lines for that label must be vertex-simple paths
in the graph, pairwise edge-disjoint, cover every edge, and number at most floor(n/2).
Also cross-checks n and m against the original probe row for that label.
"""
import sys
from collections import defaultdict


def parse_g6(s):
    b = s.encode()
    if b[0] == ord("~"):
        n = (b[1] - 63) << 12 | (b[2] - 63) << 6 | (b[3] - 63)
        st = 4
    else:
        n, st = b[0] - 63, 1
    bits = [((c - 63) >> k) & 1 for c in b[st:] for k in range(5, -1, -1)]
    E, t = set(), 0
    for j in range(1, n):
        for i in range(j):
            if bits[t]:
                E.add((i, j))
            t += 1
    return n, E


graphs = [l.rstrip("\n").split("\t", 1) for l in open(sys.argv[1]) if l.strip()]
paths = defaultdict(list)
for l in open(sys.argv[2]):
    _, label, vs = l.rstrip("\n").split("\t")
    paths[label].append([int(x) for x in vs.split()])
probe = {r.split("\t")[1]: r.split("\t") for r in open(sys.argv[3])}
ok = bad = 0
for g6, label in graphs:
    n, E = parse_g6(g6)
    pr = probe[label]
    good = int(pr[2]) == n and int(pr[3]) == len(E)
    used = set()
    ps = paths.get(label, [])
    for p in ps:
        good &= len(p) >= 2 and len(set(p)) == len(p) and all(0 <= v < n for v in p)
        for a, b in zip(p, p[1:]):
            e = (min(a, b), max(a, b))
            good &= e in E and e not in used
            used.add(e)
    good &= used == E and 0 < len(ps) <= n // 2
    ok += good
    bad += not good
    if not good:
        print("FAILED:", label)
print(f"check_paths: {ok} verified, {bad} failed, of {len(graphs)} graphs")
sys.exit(1 if bad else 0)
