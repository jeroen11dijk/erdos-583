"""Walecki labelling of a removed-edge graph F (experiment A, 2026-11-23).

K_{2k+1} on Z_{2k} + {inf}: Walecki cycle i = inf, i, i+1, i-1, ..., i+k, inf.
Edge {a,b} lies in cycle ((a+b) mod 2k) // 2, edge {inf,a} in cycle a mod k
(checked for k = 2..11 against the explicit cycles, see selftest()).
A labelling = injective map V(F) -> Z_{2k} + {inf} putting the k edges of F in k distinct
cycles. Then K_{2k+1} - F = k Hamiltonian paths (cut each cycle at its F-edge).

Input: graph6 lines of F (k = number of edges). Output per graph: g6, k, labels or NONE.
Exhaustive backtracking, so NONE means no Walecki labelling exists for that F.
"""
import sys

INF = -1


def parse_g6(s):
    n = ord(s[0]) - 63
    bits = []
    for ch in s[1:]:
        v = ord(ch) - 63
        bits += [(v >> (5 - i)) & 1 for i in range(6)]
    edges, p = [], 0
    for j in range(1, n):
        for i in range(j):
            if bits[p]:
                edges.append((i, j))
            p += 1
    return n, edges


def cls(a, b, k):
    if a == INF:
        return b % k
    if b == INF:
        return a % k
    return ((a + b) % (2 * k)) // 2


def local(n, edges, k, rng, steps=20000):
    """min-conflicts search: labels injective into Z_2k + inf, cost = sum over classes of
    (edges in class choose 2). Moves: give a vertex on a clashing edge an unused label, or swap
    its label with another vertex. Returns labels or None."""
    labels = [INF] + list(range(2 * k))
    rng.shuffle(labels)
    lab = labels[:n]
    free = labels[n:]
    inc = [[] for _ in range(n)]
    for e, (a, b) in enumerate(edges):
        inc[a].append(e)
        inc[b].append(e)

    def ec(e):
        a, b = edges[e]
        return cls(lab[a], lab[b], k)

    cnt = [0] * k
    for e in range(len(edges)):
        cnt[ec(e)] += 1
    for _ in range(steps):
        bad = [e for e in range(len(edges)) if cnt[ec(e)] > 1]
        if not bad:
            return lab
        e = rng.choice(bad)
        v = rng.choice(edges[e])
        best, bestd = None, None
        opts = [("f", i) for i in range(len(free))] + [("s", w) for w in range(n) if w != v]
        for kind, x in rng.sample(opts, min(len(opts), 12)):
            touched = set(inc[v]) | (set(inc[x]) if kind == "s" else set())
            old = [ec(t) for t in touched]
            if kind == "f":
                lab[v], free[x] = free[x], lab[v]
            else:
                lab[v], lab[x] = lab[x], lab[v]
            new = [ec(t) for t in touched]
            # change in cost = sum over affected classes of C(cnt,2) after minus before
            after = {c: cnt[c] for c in set(old) | set(new)}
            for c in old:
                after[c] -= 1
            for c in new:
                after[c] += 1
            delta = sum(x * (x - 1) - cnt[c] * (cnt[c] - 1) for c, x in after.items()) // 2
            if kind == "f":
                lab[v], free[x] = free[x], lab[v]
            else:
                lab[v], lab[x] = lab[x], lab[v]
            if bestd is None or delta < bestd or (delta == bestd and rng.random() < 0.5):
                best, bestd = (kind, x, touched, old, new), delta
        kind, x, touched, old, new = best
        if bestd > 0 and rng.random() > 0.05:
            continue
        if kind == "f":
            lab[v], free[x] = free[x], lab[v]
        else:
            lab[v], lab[x] = lab[x], lab[v]
        for c in old:
            cnt[c] -= 1
        for c in new:
            cnt[c] += 1
    return None


def solve(n, edges, k):
    import random
    rng = random.Random(0)
    for _ in range(5):
        lab = local(n, edges, k, rng)
        if lab is not None:
            return lab
    return exact(n, edges, k)


def exact(n, edges, k):
    adj = [[] for _ in range(n)]
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    # order: start at max degree, then always the vertex with most labelled neighbours
    order, placed = [], set()
    while len(order) < n:
        cand = [v for v in range(n) if v not in placed]
        v = max(cand, key=lambda v: (sum(w in placed for w in adj[v]), len(adj[v])))
        order.append(v)
        placed.add(v)
    pos = {v: i for i, v in enumerate(order)}
    back = [[w for w in adj[v] if pos[w] < pos[v]] for v in order]
    lab = [None] * n
    used_lab, used_cls = set(), set()
    labels = [INF] + list(range(2 * k))
    # rec recurses once per vertex; trees with k = 2000 need depth ~2000 (default limit 1000).
    # Python 3.12+ keeps pure-Python recursion off the C stack, so raising the limit is enough.
    sys.setrecursionlimit(max(sys.getrecursionlimit(), n + 1000))

    def rec(i):
        if i == n:
            return True
        v = order[i]
        # symmetry: shifting all finite labels by +1 shifts every class by +1,
        # so the first vertex may be fixed to 0 or inf
        choices = [0, INF] if i == 0 else labels
        for a in choices:
            if a in used_lab:
                continue
            cs = [cls(a, lab[w], k) for w in back[i]]
            if len(set(cs)) != len(cs) or any(c in used_cls for c in cs):
                continue
            lab[v] = a
            used_lab.add(a)
            used_cls.update(cs)
            if rec(i + 1):
                return True
            used_lab.discard(a)
            used_cls.difference_update(cs)
            lab[v] = None
        return False

    return lab if rec(0) else None


def selftest():
    for k in range(2, 12):
        m = 2 * k
        for i in range(k):
            seq = [i] + [x for j in range(1, k + 1) for x in ((i + j) % m, (i - j) % m)][: m - 1]
            cyc = [INF] + seq + [INF]
            for a, b in zip(cyc, cyc[1:]):
                assert cls(a, b, k) == i


def main():
    """--quiet: print only graphs without a labelling, then 'COUNT graphs none'."""
    selftest()
    quiet = "--quiet" in sys.argv
    total = none = 0
    for line in sys.stdin:
        g = line.split()[0]
        n, edges = parse_g6(g)
        k = len(edges)
        lab = solve(n, edges, k)
        total += 1
        if lab is not None:  # independent check
            assert len(set(lab)) == n
            assert sorted(cls(lab[a], lab[b], k) for a, b in edges) == list(range(k))
        else:
            none += 1
        if lab is None or not quiet:
            print(g, k, "NONE" if lab is None else ",".join("inf" if x == INF else str(x) for x in lab))
            sys.stdout.flush()
    if quiet:
        print("COUNT", total, none)


if __name__ == "__main__":
    main()
