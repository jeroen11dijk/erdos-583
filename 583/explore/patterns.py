"""For graphs where p exceeds max(odd/2 + hanging blocks, edge bound, degree bound), tabulate the
leaf blocks: (vertices, edges, odd inner vertices)."""
import sys
from collections import Counter
import networkx as nx
from excess import hanging_blocks

patterns = Counter()
for path in sys.argv[1:]:
    for line in open(path):
        g6, _m, p = line.split("\t")
        g = nx.from_graph6_bytes(g6.encode())
        n, m = g.number_of_nodes(), g.number_of_edges()
        odd = sum(1 for v in g if g.degree(v) % 2)
        delta = max(d for _, d in g.degree())
        bound = max(odd // 2 + hanging_blocks(g), -(-m // (n - 1)), -(-delta // 2))
        if int(p) == bound:
            continue
        cuts = set(nx.articulation_points(g))
        leaves = []
        for b in nx.biconnected_components(g):
            if len(b) < 3 or len(b & cuts) > 1:
                continue
            inner = b - cuts
            sub = g.subgraph(b)
            leaves.append((len(b), sub.number_of_edges(), sum(1 for v in inner if g.degree(v) % 2)))
        patterns[(int(p) - bound, tuple(sorted(leaves)))] += 1
for key, count in patterns.most_common(15):
    print(count, "gap", key[0], "leaf blocks (verts, edges, odd inner):", key[1])
