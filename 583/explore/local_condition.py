# Test: sum of block costs is tight  <=>  at every cut vertex v, each block's demand
# D(B,v) <= sum of the other blocks' capacities C(B',v) + [v odd].
import sys, itertools
sys.path.insert(0, sys.argv[1])
import networkx as nx
from blocks import profile
from collections import Counter

def analyse(g):
    cuts = set(nx.articulation_points(g)); odd = {x for x in g if g.degree(x) % 2}
    blocks = []
    for b in nx.biconnected_components(g):
        sub = g.subgraph(b); order = sorted(b); pos = {x: i for i, x in enumerate(order)}
        roots = sorted(b & cuts)
        prof = profile(len(order), [(pos[a], pos[c]) for a, c in sub.edges()], [pos[r] for r in roots])
        oi = sum(1 for x in b - cuts if x in odd)
        xs = {t: r - (oi + sum(t)) // 2 for t, r in prof.items()}
        blocks.append((roots, xs))
    lb = sum(min(xs.values()) for _, xs in blocks)
    # exact: is there a min-cost choice with zero penalties?
    mins = [[t for t, x in xs.items() if x == min(xs.values())] for _, xs in blocks]
    tight = False
    for choice in itertools.product(*mins):
        at = {}
        for (roots, _), t in zip(blocks, choice):
            for r, k in zip(roots, t): at.setdefault(r, []).append(k)
        if all(max(ks) - (sum(ks) - max(ks)) - (v in odd) <= 0 for v, ks in at.items()):
            tight = True; break
    local = True
    for v in cuts:
        here = []
        for (roots, _), ts in zip(blocks, mins):
            if v in roots:
                i = roots.index(v); vals = [t[i] for t in ts]
                here.append((min(vals), max(vals)))
        for j, (d, _) in enumerate(here):
            if d > sum(c for k, (_, c) in enumerate(here) if k != j) + (v in odd): local = False
    return tight, local

if __name__ == "__main__":
    stats = Counter(); ex = {}
    for path in sys.argv[2:]:
        for line in open(path):
            g6 = line.split("\t")[0].strip()
            g = nx.from_graph6_bytes(g6.encode())
            key = analyse(g); stats[key] += 1; ex.setdefault(key, g6)
    for k in sorted(stats): print("tight=%s local=%s" % k, stats[k], ex[k])
