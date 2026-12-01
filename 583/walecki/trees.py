"""Experiment 1 (2026-11-23): does a leaf-by-leaf greedy find Walecki labellings of trees?

Theory under test: every tree with k edges has a Walecki labelling (labels Z_2k + inf, edge
a-b in class ((a+b) mod 2k)//2, inf-a in class a mod k, all k classes different), and a
simple greedy finds one: label the root, then each vertex in BFS order with a random free
label whose edge to its parent lands in a free class.

For each tree family and size k: run the greedy T times, report the success rate and where
it gets stuck. Trees where every greedy try fails go to the local search + exact fallback of
label.py (so a final NONE would be a real counterexample).

Usage: python3 trees.py FAMILY K TREES TRIES SEED
Output: TREE <TAB> family <TAB> k <TAB> tree# <TAB> greedy_successes/TRIES <TAB> mean stuck
        fraction <TAB> status (greedy | local | NONE)
"""
import random
import sys

INF = -1


def cls(a, b, k):
    if a == INF:
        return b % k
    if b == INF:
        return a % k
    return ((a + b) % (2 * k)) // 2


# ---------- tree families (parent arrays: parent[v] < v is not required; edges list) ----------

def prufer(rng, n):
    if n <= 2:
        return [(0, 1)][: n - 1]
    seq = [rng.randrange(n) for _ in range(n - 2)]
    deg = [1] * n
    for x in seq:
        deg[x] += 1
    import heapq
    leaves = [v for v in range(n) if deg[v] == 1]
    heapq.heapify(leaves)
    edges = []
    for x in seq:
        leaf = heapq.heappop(leaves)
        edges.append((leaf, x))
        deg[x] -= 1
        if deg[x] == 1:
            heapq.heappush(leaves, x)
    a, b = heapq.heappop(leaves), heapq.heappop(leaves)
    edges.append((a, b))
    return edges


def recursive(rng, n):
    return [(v, rng.randrange(v)) for v in range(1, n)]


def caterpillar(rng, n):
    s = max(2, n // 3)
    edges = [(i, i + 1) for i in range(s - 1)]
    edges += [(v, rng.randrange(s)) for v in range(s, n)]
    return edges


def spider(rng, n):
    legs = max(2, int(n ** 0.5))
    edges, nxt = [], 1
    ends = [0] * legs
    while nxt < n:
        i = rng.randrange(legs)
        edges.append((ends[i], nxt))
        ends[i] = nxt
        nxt += 1
    return edges


def binary(rng, n):
    deg = [0] * n
    edges = []
    open_ = [0]
    for v in range(1, n):
        p = rng.choice(open_)
        edges.append((v, p))
        deg[p] += 1
        deg[v] += 1
        if deg[p] >= 3:
            open_.remove(p)
        open_.append(v)
    return edges


def double_star(rng, n):
    edges = [(0, 1)]
    edges += [(v, rng.randrange(2)) for v in range(2, n)]
    return edges


def hubs(rng, n, h=5):
    """h hubs on a path, every other vertex a leaf on a random hub (few huge degrees)."""
    edges = [(i, i + 1) for i in range(h - 1)]
    edges += [(v, rng.randrange(h)) for v in range(h, n)]
    return edges


def path(rng, n):
    p = list(range(n))
    return list(zip(p, p[1:]))


FAMILIES = {"prufer": prufer, "recursive": recursive, "caterpillar": caterpillar,
            "spider": spider, "binary": binary, "doublestar": double_star, "hubs": hubs,
            "path": path}


# ---------- greedy ----------

def greedy(n, adj, k, rng):
    """returns (labels or None, number of vertices labelled before getting stuck)"""
    root = max(range(n), key=lambda v: len(adj[v]))
    lab = [None] * n
    used_lab = set()
    free_cls = list(range(k))
    pos = {c: i for i, c in enumerate(free_cls)}

    def take_cls(c):
        i = pos.pop(c)
        last = free_cls.pop()
        if last != c:
            free_cls[i] = last
            pos[last] = i

    lab[root] = INF if rng.random() < 0.5 else 0
    used_lab.add(lab[root])
    order, head = [root], 0
    seen = {root}
    while head < len(order):
        u = order[head]
        head += 1
        for w in adj[u]:
            if w in seen:
                continue
            seen.add(w)
            b = lab[u]
            # candidate (label, class) pairs: try free classes in random order
            cands = []
            m = len(free_cls)
            for j in rng.sample(range(m), m) if m < 64 else (rng.randrange(m) for _ in range(4 * m)):
                c = free_cls[j]
                if b == INF:
                    opts = [c, c + k]
                else:
                    opts = [(2 * c - b) % (2 * k), (2 * c + 1 - b) % (2 * k)]
                    if b % k == c:
                        opts.append(INF)
                opts = [a for a in opts if a not in used_lab]
                if opts:
                    cands.append((rng.choice(opts), c))
                    break
            if not cands:
                # exhaustive fallback over all free classes before declaring stuck
                for c in list(free_cls):
                    if b == INF:
                        opts = [c, c + k]
                    else:
                        opts = [(2 * c - b) % (2 * k), (2 * c + 1 - b) % (2 * k)]
                        if b % k == c:
                            opts.append(INF)
                    opts = [a for a in opts if a not in used_lab]
                    if opts:
                        cands.append((rng.choice(opts), c))
                        break
            if not cands:
                return None, len(used_lab)
            a, c = cands[0]
            lab[w] = a
            used_lab.add(a)
            take_cls(c)
            order.append(w)
    return lab, n


def check(n, edges, k, lab):
    assert len(set(lab)) == n
    assert sorted(cls(lab[a], lab[b], k) for a, b in edges) == list(range(k))


def main():
    fam, k, trees, tries, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
    rng = random.Random(f"{fam}-{k}-{seed}")
    n = k + 1
    for t in range(trees):
        edges = FAMILIES[fam](rng, n)
        adj = [[] for _ in range(n)]
        for a, b in edges:
            adj[a].append(b)
            adj[b].append(a)
        succ, stuck = 0, []
        for _ in range(tries):
            lab, got = greedy(n, adj, k, rng)
            if lab is not None:
                check(n, edges, k, lab)
                succ += 1
            else:
                stuck.append(got / n)
        status = "greedy" if succ else "?"
        if not succ:
            sys.path.insert(0, __file__.rsplit("/", 1)[0])
            from label import solve
            lab = solve(n, edges, k)
            if lab is None:
                status = "NONE"
            else:
                check(n, edges, k, lab)
                status = "local"
        ms = sum(stuck) / len(stuck) if stuck else 1.0
        print("TREE", fam, k, t, f"{succ}/{tries}", f"{ms:.3f}", status, sep="\t", flush=True)


main()
