"""Compare the excess p(G) - odd(G)/2 with structural counts, for graphs in g6/m/p TSV files.

Usage: python3 excess.py data/outerplanar-*.tsv
"""

import sys
from collections import Counter

import networkx as nx


def hanging_blocks(graph):
    """Leaf blocks other than a single edge whose vertices, apart from the cut vertex, all have
    even degree. A 2-connected graph is its own block and counts when every degree is even."""
    cuts = set(nx.articulation_points(graph))
    count = 0
    for block in nx.biconnected_components(graph):
        if len(block) < 3:
            continue
        block_cuts = block & cuts
        if len(block_cuts) > 1:
            continue
        inner = block - block_cuts
        if all(graph.degree(v) % 2 == 0 for v in inner):
            count += 1
    return count


def main(paths):
    mismatches = Counter()
    examples = {}
    total = 0
    for path in paths:
        for line in open(path):
            g6, _edges, p = line.split("\t")
            graph = nx.from_graph6_bytes(g6.encode())
            odd = sum(1 for v in graph if graph.degree(v) % 2)
            n = graph.number_of_nodes()
            m = graph.number_of_edges()
            delta = max(d for _, d in graph.degree())
            bound = max(odd // 2 + hanging_blocks(graph), -(-m // (n - 1)), -(-delta // 2))
            excess = int(p) - odd // 2
            predicted = bound - odd // 2
            total += 1
            key = (graph.number_of_nodes(), excess, predicted)
            if excess != predicted:
                mismatches[key] += 1
                examples.setdefault(key, g6)
    print(f"graphs={total} mismatches={sum(mismatches.values())}")
    for key, count in sorted(mismatches.items()):
        n, excess, predicted = key
        print(f"n={n} excess={excess} predicted={predicted} count={count} e.g. {examples[key]}")


if __name__ == "__main__":
    main(sys.argv[1:])
