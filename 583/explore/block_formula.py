# excess(G) = min over t of sum_B x_B(t_B) + sum_v max(0, (tmax - trest - [v odd]) / 2); compare with p.
import sys, itertools
sys.path.insert(0, sys.argv[1])
import networkx as nx
from blocks import profile
from collections import Counter
stats = Counter(); ex = {}
for path in sys.argv[2:]:
    for line in open(path):
        g6, _m, p = line.split("\t"); p = int(p)
        g = nx.from_graph6_bytes(g6.encode())
        cuts = set(nx.articulation_points(g))
        odd = {x for x in g if g.degree(x) % 2}
        blocks = []
        for b in nx.biconnected_components(g):
            sub = g.subgraph(b); order = sorted(b); pos = {x: i for i, x in enumerate(order)}
            roots = sorted(b & cuts)
            prof = profile(len(order), [(pos[a], pos[c]) for a, c in sub.edges()], [pos[r] for r in roots])
            oi = sum(1 for x in b - cuts if x in odd)
            xs = {t: r - (oi + sum(t)) // 2 for t, r in prof.items()}
            blocks.append((roots, xs))
        lb = sum(min(xs.values()) for _, xs in blocks)
        best = None
        for choice in itertools.product(*[list(xs.items()) for _, xs in blocks]):
            tot = sum(x for _, x in choice)
            if best is not None and tot >= best: continue
            at = {}
            for (roots, _), (t, _) in zip(blocks, choice):
                for r, k in zip(roots, t): at.setdefault(r, []).append(k)
            for v, ks in at.items():
                mx = max(ks); tot += max(0, (mx - (sum(ks) - mx) - (v in odd)) // 2)
            best = tot if best is None else min(best, tot)
        excess = p - len(odd) // 2
        n = g.number_of_nodes()
        key = (n, "dp_ok" if best == excess else "DP_WRONG", "sum_tight" if lb == excess else f"gap{excess-lb}")
        stats[key] += 1; ex.setdefault(key, g6)
for k in sorted(stats): print(k, stats[k], ex[k])
