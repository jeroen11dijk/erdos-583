import sys
import networkx as nx
for g6 in sys.argv[1:]:
    g = nx.from_graph6_bytes(g6.encode())
    print(g6, "edges", sorted(g.edges()), "deg", dict(g.degree()))
    print("  blocks", [sorted(b) for b in nx.biconnected_components(g)], "cuts", sorted(nx.articulation_points(g)))
