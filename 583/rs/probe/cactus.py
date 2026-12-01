"""Cactus conjecture test (2026-11-23).

A cactus: connected graph in which every block is a single edge or a cycle.
A hanging cycle: a cycle with exactly one vertex of degree >= 3 (all others degree 2).
Lower bound (proven, 'Gallai — slow intro, part 3'): p(G) >= odd/2 + hanging cycles,
because each hanging cycle forces 2 path ends on its degree-2 vertices.
Conjecture: equality for every cactus that is not a single cycle (a cycle needs 2).

Usage: python3 cactus.py < graphs.g6   (any graphs; non-cacti are skipped)
Output: g6 <TAB> n <TAB> m <TAB> odd <TAB> cycles <TAB> hanging <TAB> bound
"""
import sys

sys.setrecursionlimit(10000)


def parse_g6(s):
    if s[0] == "~":
        n = ((ord(s[1]) - 63) << 12) | ((ord(s[2]) - 63) << 6) | (ord(s[3]) - 63)
        body = s[4:]
    else:
        n = ord(s[0]) - 63
        body = s[1:]
    bits = []
    for ch in body:
        v = ord(ch) - 63
        bits += [(v >> (5 - i)) & 1 for i in range(6)]
    edges, p = [], 0
    for j in range(1, n):
        for i in range(j):
            if bits[p]:
                edges.append((i, j))
            p += 1
    return n, edges


def blocks(n, adj):
    """biconnected components as lists of edges (Tarjan, iterative)."""
    disc, low = [-1] * n, [0] * n
    t, out, stack = 0, [], []
    for root in range(n):
        if disc[root] != -1:
            continue
        disc[root] = low[root] = t
        t += 1
        it = [(root, -1, iter(adj[root]))]
        while it:
            v, parent, nbrs = it[-1]
            advanced = False
            for w in nbrs:
                if disc[w] == -1:
                    stack.append((v, w))
                    disc[w] = low[w] = t
                    t += 1
                    it.append((w, v, iter(adj[w])))
                    advanced = True
                    break
                elif w != parent and disc[w] < disc[v]:
                    stack.append((v, w))
                    low[v] = min(low[v], disc[w])
            if advanced:
                continue
            it.pop()
            if it:
                u = it[-1][0]
                low[u] = min(low[u], low[v])
                if low[v] >= disc[u]:
                    comp = []
                    while True:
                        e = stack.pop()
                        comp.append(e)
                        if e == (u, v):
                            break
                    out.append(comp)
    return out


def analyse(n, edges):
    adj = [[] for _ in range(n)]
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    deg = [len(x) for x in adj]
    cycles = []
    for comp in blocks(n, adj):
        vs = {x for e in comp for x in e}
        if len(comp) == 1:
            continue
        if len(comp) != len(vs):
            return None  # block is neither an edge nor a cycle
        cycles.append(vs)
    odd = sum(d % 2 for d in deg)
    hanging = sum(1 for vs in cycles if sum(deg[v] >= 3 for v in vs) == 1)
    if len(cycles) == 1 and len(edges) == n:
        bound = 2 if all(d == 2 for d in deg) else odd // 2 + hanging
    else:
        bound = odd // 2 + hanging
    if all(d == 2 for d in deg):
        bound = 2
    return odd, len(cycles), hanging, bound


def main():
    for line in sys.stdin:
        g = line.split()[0]
        n, edges = parse_g6(g)
        r = analyse(n, edges)
        if r is None:
            continue
        print(g, n, len(edges), *r, sep="\t")


if __name__ == "__main__":
    main()
