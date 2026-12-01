"""Unzip construction for 'tree + hanging cycles' graphs (2026-11-23).

Theory: if G is connected, every cycle of G hangs at one vertex (all its other vertices have
degree 2), and G is not itself a cycle, then G splits into (odd + 2 * hanging cycles) / 2
paths. This is the lower bound from 'Gallai — slow intro, part 3', so it is exact.

Construction:
1. Open each hanging cycle h, c1, ..., cL, h at cL: split cL into a copy on c(L-1) and a copy
   on h. The result T is a tree.
2. At every vertex of T, pair up the incident edges (a path passes straight through a pair)
   so that the two edges of one hanging cycle at its hub are never paired with each other.
3. Follow the pairings: in a tree every such trail is a path. Glue the cL copies back.

Input: graph6 <TAB> label lines (gen.py hanging). Output per graph:
UNZIP <TAB> label <TAB> n <TAB> m <TAB> odd <TAB> cycles <TAB> forced <TAB> paths <TAB> ok
Every split is checked independently (simple paths, edge-disjoint, covers E(G)).
"""
import sys
from collections import defaultdict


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


def hanging_cycles(n, adj):
    """maximal runs of degree-2 vertices whose two ends attach to the same vertex h.
    Returns list of (h, [c1, ..., cL])."""
    seen, out = set(), []
    for s in range(n):
        if len(adj[s]) != 2 or s in seen:
            continue
        # walk both directions to the run's ends
        run = [s]
        ends = []
        for start_dir in adj[s]:
            prev, cur, part = s, start_dir, []
            while len(adj[cur]) == 2 and cur != s:
                part.append(cur)
                nxt = adj[cur][0] if adj[cur][0] != prev else adj[cur][1]
                prev, cur = cur, nxt
            if cur == s:  # G is a cycle
                return None
            ends.append((cur, part))
        (h1, p1), (h2, p2) = ends
        run = list(reversed(p1)) + [s] + p2
        seen.update(run)
        if h1 == h2:
            out.append((h1, run))
        else:
            raise ValueError("degree-2 run between two different vertices: not a hanging cycle graph")
    return out


def unzip(n, edges):
    adj = [[] for _ in range(n)]
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    cyc = hanging_cycles(n, adj)
    if cyc is None:
        return None, 0
    # tree T: vertex ids 0..n-1 plus one extra copy per cycle (copy of cL on the hub side)
    T = defaultdict(list)  # vertex -> list of (neighbour, edge id in T)
    orig = {}  # T vertex -> G vertex
    for v in range(n):
        orig[v] = v
    tedges = []
    cyc_edges = set()
    hub_pair = {}  # T edge id -> cycle index, for the two hub edges of each cycle
    nxt = n
    for ci, (h, run) in enumerate(cyc):
        cL = run[-1]
        copy = nxt
        nxt += 1
        orig[copy] = cL
        chain = [h] + run  # h, c1, ..., cL  (cL keeps the edge to c(L-1))
        for a, b in zip(chain, chain[1:]):
            tedges.append((a, b))
            cyc_edges.add(frozenset((a, b)))
        tedges.append((h, copy))
        cyc_edges.add(frozenset((h, cL)))
        hub_pair[len(tedges) - 1] = ci
        hub_pair[len(tedges) - 1 - len(run)] = ci  # edge h-c1
    for a, b in edges:
        if frozenset((a, b)) not in cyc_edges:
            tedges.append((a, b))
    for e, (a, b) in enumerate(tedges):
        T[a].append((b, e))
        T[b].append((a, e))
    assert len(tedges) == len(T) - 1, "T is not a tree"
    # pairing at each vertex: list = first hub edges, other edges, second hub edges; pair neighbours
    pair = {}  # (vertex, edge) -> partner edge
    for v, inc in T.items():
        firsts, seconds, others, seen_c = [], [], [], set()
        for w, e in inc:
            if e in hub_pair and tedges[e][0] == v and v == cyc[hub_pair[e]][0]:
                (seconds if hub_pair[e] in seen_c else firsts).append(e)
                seen_c.add(hub_pair[e])
            else:
                others.append(e)
        order = firsts + others + seconds
        for i in range(0, len(order) - 1, 2):
            a, b = order[i], order[i + 1]
            assert not (a in hub_pair and b in hub_pair and hub_pair[a] == hub_pair[b])
            pair[(v, a)] = b
            pair[(v, b)] = a
    # follow trails from unpaired edge ends
    used, paths = set(), []
    for v, inc in T.items():
        for w, e in inc:
            if (v, e) in pair or e in used:
                continue
            path, cur, ce = [v], v, e
            while True:
                used.add(ce)
                a, b = tedges[ce]
                cur = b if a == cur else a
                path.append(cur)
                if (cur, ce) not in pair:
                    break
                ce = pair[(cur, ce)]
            paths.append([orig[x] for x in path])
    assert len(used) == len(tedges)
    return paths, len(cyc)


def check(n, edges, paths):
    E = {frozenset(e) for e in edges}
    seen = set()
    for p in paths:
        assert len(set(p)) == len(p), "path repeats a vertex"
        for a, b in zip(p, p[1:]):
            e = frozenset((a, b))
            assert e in E and e not in seen
            seen.add(e)
    assert seen == E


def main():
    for line in sys.stdin:
        g, label = line.rstrip("\n").split("\t")
        n, edges = parse_g6(g)
        deg = [0] * n
        for a, b in edges:
            deg[a] += 1
            deg[b] += 1
        odd = sum(d % 2 for d in deg)
        paths, c = unzip(n, edges)
        check(n, edges, paths)
        forced = (odd + 2 * c) // 2
        ok = "ok" if len(paths) == forced else "MISMATCH"
        print("UNZIP", label, n, len(edges), odd, c, forced, len(paths), ok, sep="\t")


main()
