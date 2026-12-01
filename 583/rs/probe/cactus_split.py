"""Constructive cactus theorem test on large random cacti (2026-11-23).

Claim: a connected cactus G that is not a cycle splits into odd/2 + h paths, h = number of
hanging cycles (cycles with exactly one vertex of degree >= 3). This equals the lower bound.

Construction (the proof):
- At a vertex of degree >= 3, order its edges as [first edge of each cycle] + [bridges] +
  [second edge of each cycle] and pair neighbours in that list. No cycle's two edges get
  paired together, so the vertex is a 'break' for every cycle through it, and at most one
  edge (odd degree) is unpaired.
- At a degree-2 vertex the two edges are paired (the path runs straight on), except one chosen
  degree-2 vertex per hanging cycle, which leaves both edges unpaired (2 extra path ends).
- Every cycle now has >= 2 breaks, so following the pairings gives paths.
The script builds the split, checks it independently, and compares with the formula.

Usage: python3 cactus_split.py N GRAPHS SEED  (random cacti with N vertices)
Output: CACTUS <TAB> n <TAB> m <TAB> odd <TAB> cycles <TAB> hanging <TAB> formula <TAB> paths <TAB> ok
"""
import random
import sys


def random_cactus(rng, n):
    """grow by attaching, at a random existing vertex, a pendant edge or a new cycle (length 3..9)
    through that vertex. Attaching at cycle vertices makes cycles with several attachment points."""
    edges, cycles, N = [], [], 1
    while N < n:
        v = rng.randrange(N)
        if rng.random() < 0.4 or n - N < 2:
            edges.append((v, N))
            N += 1
        else:
            L = min(rng.randint(3, 9), n - N + 1)
            ring = [v] + list(range(N, N + L - 1))
            N += L - 1
            cyc = list(zip(ring, ring[1:] + ring[:1]))
            edges += cyc
            cycles.append(ring)
    return N, edges, cycles


def split(n, edges, cycles):
    adj = [[] for _ in range(n)]
    for e, (a, b) in enumerate(edges):
        adj[a].append(e)
        adj[b].append(e)
    deg = [len(x) for x in adj]
    cyc_of = {}  # edge id -> cycle id
    eid = {frozenset(e): i for i, e in enumerate(edges)}
    for ci, ring in enumerate(cycles):
        for a, b in zip(ring, ring[1:] + ring[:1]):
            cyc_of[eid[frozenset((a, b))]] = ci
    if all(d == 2 for d in deg):  # G is a cycle: 2 paths
        ring = cycles[0]
        return [ring[: len(ring) // 2 + 1], ring[len(ring) // 2:] + [ring[0]]], 0
    pair = {}
    hanging = 0
    cut_at = set()  # degree-2 vertices where a hanging cycle is broken
    for ci, ring in enumerate(cycles):
        if sum(deg[v] >= 3 for v in ring) == 1:
            hanging += 1
            cut_at.add(next(v for v in ring if deg[v] == 2))
    for v in range(n):
        inc = adj[v]
        if deg[v] == 2:
            if v not in cut_at:
                a, b = inc
                pair[(v, a)], pair[(v, b)] = b, a
            continue
        firsts, seconds, bridges, seen = [], [], [], set()
        for e in inc:
            if e in cyc_of:
                (seconds if cyc_of[e] in seen else firsts).append(e)
                seen.add(cyc_of[e])
            else:
                bridges.append(e)
        order = firsts + bridges + seconds
        for i in range(0, len(order) - 1, 2):
            a, b = order[i], order[i + 1]
            assert not (a in cyc_of and b in cyc_of and cyc_of[a] == cyc_of[b])
            pair[(v, a)], pair[(v, b)] = b, a
    used, paths = set(), []
    for v in range(n):
        for e in adj[v]:
            if (v, e) in pair or e in used:
                continue
            path, cur, ce = [v], v, e
            while True:
                used.add(ce)
                a, b = edges[ce]
                cur = b if a == cur else a
                path.append(cur)
                if (cur, ce) not in pair:
                    break
                ce = pair[(cur, ce)]
            paths.append(path)
    assert len(used) == len(edges), "a closed trail was left over"
    return paths, hanging


def check(edges, paths):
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
    N, G, seed = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    rng = random.Random(f"cactus-{N}-{seed}")
    for _ in range(G):
        n, edges, cycles = random_cactus(rng, N)
        deg = [0] * n
        for a, b in edges:
            deg[a] += 1
            deg[b] += 1
        odd = sum(d % 2 for d in deg)
        paths, h = split(n, edges, cycles)
        check(edges, paths)
        formula = 2 if all(d == 2 for d in deg) else odd // 2 + h
        ok = "ok" if len(paths) == formula else "MISMATCH"
        print("CACTUS", n, len(edges), odd, len(cycles), h, formula, len(paths), ok, sep="\t", flush=True)


if __name__ == "__main__":
    main()
