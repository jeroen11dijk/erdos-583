"""Path decompositions with ends counted at marked root vertices.

profile(n, edges, roots) maps each achievable tuple (ends at roots[0], ends at roots[1], ...) to the
fewest paths in a path decomposition of the graph with exactly that many path ends at each root.

Gluing at a cut vertex v: if G = B ∪ R with B ∩ R = {v}, a B-path and an R-path that both end at v
join into one path, and nothing else can be joined, so
    p(G) = min over t, s of  m_B(t) + m_R(s) - min(t, s).
`check_gluing` verifies this against the exact path numbers in the outerplanar TSV files.

Usage:
    python3 blocks.py check outerplanar-*.tsv
"""

import sys
from functools import lru_cache

import networkx as nx


def simple_paths(n, edges):
    """Every path with at least one edge, once each: (edge mask, end a, end b) with a < b."""
    adj = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        adj[u].append((v, i))
        adj[v].append((u, i))
    out = []

    def dfs(start, x, seen, mask):
        for y, i in adj[x]:
            if not seen >> y & 1:
                m2 = mask | 1 << i
                if start < y:
                    out.append((m2, start, y))
                dfs(start, y, seen | 1 << y, m2)

    for s in range(n):
        dfs(s, s, 1 << s, 0)
    return out


def profile(n, edges, roots):
    """{ends-at-roots tuple: fewest paths}."""
    m = len(edges)
    full = (1 << m) - 1
    paths = simple_paths(n, edges)
    idx = {r: k for k, r in enumerate(roots)}
    by_edge = [[] for _ in range(m)]
    for mask, a, b in paths:
        vec = [0] * len(roots)
        for x in (a, b):
            if x in idx:
                vec[idx[x]] += 1
        vec = tuple(vec)
        for i in range(m):
            if mask >> i & 1:
                by_edge[i].append((mask, vec))
    zero = tuple(0 for _ in roots)

    @lru_cache(maxsize=None)
    def rec(covered):
        if covered == full:
            return {zero: 0}
        e = (~covered & full & -(~covered & full)).bit_length() - 1
        best = {}
        for mask, vec in by_edge[e]:
            if mask & covered:
                continue
            for sub, r in rec(covered | mask).items():
                key = tuple(a + b for a, b in zip(vec, sub))
                if best.get(key, 1 << 30) > r + 1:
                    best[key] = r + 1
        return best

    res = rec(0)
    rec.cache_clear()
    return res


def side_profile(graph, nodes, v):
    """Profile of graph[nodes] rooted at v, as {t: fewest paths}."""
    sub = graph.subgraph(nodes)
    order = sorted(sub.nodes())
    pos = {x: i for i, x in enumerate(order)}
    edges = [(pos[a], pos[b]) for a, b in sub.edges()]
    return {k[0]: r for k, r in profile(len(order), edges, [pos[v]]).items()}


def glue(pb, pr):
    return min(mb + mr - min(t, s) for t, mb in pb.items() for s, mr in pr.items())


def check_gluing(paths):
    checked = bad = 0
    for path in paths:
        for line in open(path):
            g6, _m, p = line.split("\t")
            g = nx.from_graph6_bytes(g6.encode())
            for v in nx.articulation_points(g):
                comps = list(nx.connected_components(g.subgraph(set(g) - {v})))
                side = comps[0] | {v}
                rest = set(g) - comps[0]
                got = glue(side_profile(g, side, v), side_profile(g, rest, v))
                checked += 1
                if got != int(p):
                    bad += 1
                    print("MISMATCH", g6, v, got, p.strip())
    print(f"splits checked={checked} mismatches={bad}")


if __name__ == "__main__":
    if sys.argv[1] == "check":
        check_gluing(sys.argv[2:])
