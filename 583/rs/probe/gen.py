"""Structured large graphs for `gallai probe` (wide build). Prints graph6 <TAB> label.

Families (see README section "Large-graph probes"):
  hanging   tree of hubs, each with cycles hanging off it (part 3 of the study notes, scaled up).
            Label includes the forced-ends bound: (odd + 2 * hanging cycles) / 2.
  tri       Eulerian: union of random edge-disjoint triangles (every degree even, many triangles).
  hamcyc    Eulerian: union of c random edge-disjoint Hamiltonian cycles (2c-regular).
  nearclique K_{2k+1} minus k random edges (zero spare: every path must be Hamiltonian),
            with F random, a star, or a triangle plus random edges.

Usage: python3 gen.py FAMILY SEED [params...]   (deterministic per seed)
"""
import random
import sys


def g6(n, edges):
    bits = [0] * (n * (n - 1) // 2)
    for a, b in edges:
        i, j = min(a, b), max(a, b)
        bits[j * (j - 1) // 2 + i] = 1
    bits += [0] * (-len(bits) % 6)
    head = chr(n + 63) if n < 63 else "~" + "".join(chr(((n >> s) & 63) + 63) for s in (12, 6, 0))
    body = "".join(chr(int("".join(map(str, bits[i:i + 6])), 2) + 63) for i in range(0, len(bits), 6))
    return head + body


def connected(n, edges):
    adj = [[] for _ in range(n)]
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    seen, st = {0}, [0]
    while st:
        for w in adj[st.pop()]:
            if w not in seen:
                seen.add(w)
                st.append(w)
    return len(seen) == n


def hanging(rng, hubs, cyc_per_hub, lens):
    """random tree on `hubs` vertices; each hub gets cyc_per_hub hanging cycles, lengths from lens."""
    edges = [(i, rng.randrange(i)) for i in range(1, hubs)]
    n, cycles = hubs, 0
    for h in range(hubs):
        for _ in range(cyc_per_hub):
            L = rng.choice(lens)
            new = list(range(n, n + L - 1))
            n += L - 1
            ring = [h] + new + [h]
            edges += list(zip(ring, ring[1:]))
            cycles += 1
    deg = [0] * n
    for a, b in edges:
        deg[a] += 1
        deg[b] += 1
    odd = sum(d % 2 for d in deg)
    forced = (odd + 2 * cycles + 1) // 2
    return n, edges, f"hanging hubs={hubs} cyc/hub={cyc_per_hub} lens={lens} cycles={cycles} forced={forced}"


def tri(rng, n, target_deg):
    used, edges = set(), []
    deg = [0] * n
    fails = 0
    while fails < 20000 and sum(deg) < n * target_deg:
        a, b, c = rng.sample(range(n), 3)
        es = [frozenset(p) for p in ((a, b), (b, c), (a, c))]
        if any(e in used for e in es) or max(deg[a], deg[b], deg[c]) >= target_deg + 2:
            fails += 1
            continue
        for e in es:
            used.add(e)
            edges.append(tuple(e))
        for v in (a, b, c):
            deg[v] += 2
    if not connected(n, edges) or min(deg) == 0:
        return None
    return n, edges, f"tri n={n} target_deg={target_deg} maxdeg={max(deg)}"


def hamcyc(rng, n, c):
    used, edges = set(), []
    for _ in range(c):
        for _attempt in range(2000):
            p = list(range(n))
            rng.shuffle(p)
            cyc = [frozenset((p[i], p[(i + 1) % n])) for i in range(n)]
            if not any(e in used for e in cyc):
                break
        else:
            return None
        used.update(cyc)
        edges += [tuple(e) for e in cyc]
    return n, edges, f"hamcyc n={n} cycles={c} deg={2 * c}"


def nearclique(rng, k, shape):
    n = 2 * k + 1
    allE = [(i, j) for i in range(n) for j in range(i + 1, n)]
    if shape == "star":
        F = {(0, j) for j in range(1, k + 1)}
    elif shape == "triangle":
        F = {(0, 1), (1, 2), (0, 2)}
        while len(F) < k:
            F.add(tuple(sorted(rng.sample(range(n), 2))))
    else:
        F = set()
        while len(F) < k:
            F.add(tuple(sorted(rng.sample(range(n), 2))))
    edges = [e for e in allE if e not in F]
    return n, edges, f"nearclique n={n} k={k} F={shape}"


def main():
    fam, seed = sys.argv[1], int(sys.argv[2])
    p = sys.argv[3:]
    rng = random.Random(f"{fam}-{seed}-{'-'.join(p)}")
    if fam == "hanging":
        r = hanging(rng, int(p[0]), int(p[1]), [int(x) for x in p[2].split(",")])
    elif fam == "tri":
        r = tri(rng, int(p[0]), int(p[1]))
    elif fam == "hamcyc":
        r = hamcyc(rng, int(p[0]), int(p[1]))
    elif fam == "nearclique":
        r = nearclique(rng, int(p[0]), p[1])
    else:
        raise SystemExit(f"unknown family {fam}")
    if r is None:
        return
    n, edges, label = r
    if n > 128:  # wide build limit
        return
    print(f"{g6(n, edges)}\t{label} seed={seed}")


main()
