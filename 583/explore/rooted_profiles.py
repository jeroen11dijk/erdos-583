# For every 2-connected graph on n vertices (g6 on stdin) and every root orbit: excess profile x(t).
import sys
sys.path.insert(0, sys.argv[1])
import networkx as nx
from blocks import profile
from networkx.algorithms.isomorphism import GraphMatcher
for line in sys.stdin:
    g6 = line.strip()
    g = nx.from_graph6_bytes(g6.encode())
    n = g.number_of_nodes(); edges = list(g.edges())
    outer = nx.check_planarity(nx.Graph(list(g.edges()) + [(n, x) for x in g]))[0]
    seen = set()
    orb = {}
    for a in GraphMatcher(g, g).isomorphisms_iter():
        for x in g: orb.setdefault(x, set()).add(a[x])
    for v in g:
        rep = min(orb[v])
        if rep in seen: continue
        seen.add(rep)
        prof = {k[0]: r for k, r in profile(n, edges, [v]).items()}
        oi = sum(1 for x in g if x != v and g.degree(x) % 2)
        x = {t: prof[t] - (oi + t) // 2 for t in sorted(prof)}
        c = min(x.values())
        print(g6, "outer" if outer else "-", f"n={n} m={len(edges)} root={v} deg={g.degree(v)}",
              "inner_degs=" + "".join(str(g.degree(y)) for y in sorted(g) if y != v),
              "x=" + ",".join(f"{t}:{x[t]}" for t in x), f"cost={c}",
              "best_t=" + ",".join(str(t) for t in x if x[t] == c), sep="\t")
