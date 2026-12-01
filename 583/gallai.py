#!/usr/bin/env python3
"""Path decompositions for Erdős problem #583 (Gallai's path decomposition conjecture).

Claim: every connected graph on n vertices splits into at most ceil(n/2) edge-disjoint
paths (every edge in exactly one path; a path never repeats a vertex).
Stronger form (Bonamy–Perrett question): at most floor(n/2) paths, unless the graph is an
"odd semi-clique" = K_{2k+1} with at most k-1 edges removed.

Usage (graphs in graph6 format on stdin, e.g. from nauty's `geng -c 7`):
    geng -cq 7 | python3 gallai.py exact      # exact path number p(G) for every graph
    geng -cq 9 | python3 gallai.py verify     # check the stronger form, emit stats
    python3 gallai.py run 9 --jobs 16         # same, geng split into 16 parallel slices
"""
import subprocess
import sys
import time
from multiprocessing import Pool


# ---------------------------------------------------------------- graph basics

def parse_g6(line):
    """graph6 -> (n, [(i, j), ...]). Only n < 63, which is all we ever need."""
    s = line.strip()
    n = ord(s[0]) - 63
    bits = []
    for ch in s[1:]:
        v = ord(ch) - 63
        for b in range(5, -1, -1):
            bits.append((v >> b) & 1)
    edges, k = [], 0
    for j in range(1, n):          # graph6 stores the upper triangle column by column
        for i in range(j):
            if bits[k]:
                edges.append((i, j))
            k += 1
    return n, edges


def is_odd_semi_clique(n, m):
    """K_{2k+1} minus at most k-1 edges. Only the edge count matters for this."""
    if n % 2 == 0:
        return False
    k = (n - 1) // 2
    return m >= n * (n - 1) // 2 - (k - 1)


class Graph:
    """Edges are numbered 0..m-1; a set of edges is an int bitmask."""

    def __init__(self, n, edges):
        self.n, self.edges, self.m = n, edges, len(edges)
        self.inc = [[] for _ in range(n)]          # vertex -> [(edge index, neighbour)]
        for idx, (a, b) in enumerate(edges):
            self.inc[a].append((idx, b))
            self.inc[b].append((idx, a))
        self.full = (1 << self.m) - 1
        self.failed = {}                           # mask -> largest k known to fail

    # -------------------------------------------------------- lower bound

    def lower_bound(self, mask):
        """Paths needed for the edges in `mask`, from three facts:
        1. every path lives inside one connected component,
        2. an odd-degree vertex is the end of at least one path, a path has two ends,
        3. a path in a component with v vertices has at most v-1 edges."""
        n = self.n
        deg = [0] * n
        parent = list(range(n))

        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        mm = mask
        while mm:
            low = mm & -mm
            a, b = self.edges[low.bit_length() - 1]
            deg[a] += 1
            deg[b] += 1
            ra, rb = find(a), find(b)
            if ra != rb:
                parent[ra] = rb
            mm ^= low
        comp = {}                                   # root -> [vertices, edges*2, odd]
        for v in range(n):
            if deg[v]:
                c = comp.setdefault(find(v), [0, 0, 0])
                c[0] += 1
                c[1] += deg[v]
                c[2] += deg[v] & 1
        total = 0
        for verts, deg_sum, odd in comp.values():
            e = deg_sum // 2
            total += max(1, odd // 2, -(-e // (verts - 1)))
        return total

    # -------------------------------------------------------- path enumeration

    def paths_from(self, v, mask):
        """All paths in `mask` that start at v: yields (edge mask, vertex list)."""
        out = []

        def dfs(u, used, seen, seq):
            for idx, w in self.inc[u]:
                bit = 1 << idx
                if mask & bit and not (seen >> w) & 1:
                    seq.append(w)
                    out.append((used | bit, list(seq)))
                    dfs(w, used | bit, seen | (1 << w), seq)
                    seq.pop()

        dfs(v, 0, 1 << v, [v])
        return out

    def paths_through(self, e, mask):
        """All paths in `mask` that use edge e."""
        a, b = self.edges[e]
        out = []
        # forward part: a - b - ... ; backward part extends from a
        fwd = [((1 << e), (1 << a) | (1 << b), [a, b])]

        def dfs(u, used, seen, seq, store):
            for idx, w in self.inc[u]:
                bit = 1 << idx
                if mask & bit and not (used & bit) and not (seen >> w) & 1:
                    seq.append(w)
                    store.append((used | bit, seen | (1 << w), list(seq)))
                    dfs(w, used | bit, seen | (1 << w), seq, store)
                    seq.pop()

        dfs(b, 1 << e, (1 << a) | (1 << b), [a, b], fwd)
        for used, seen, seq in fwd:
            out.append((used, seq))
            back = []
            dfs(a, used, seen, [a], back)
            for used2, _, seq2 in back:
                out.append((used2, seq2[::-1] + seq[1:]))
        return out

    # -------------------------------------------------------- search

    def decompose(self, k, mask=None):
        """A list of at most k paths (vertex lists) covering `mask` exactly, or None."""
        if mask is None:
            mask = self.full
        if mask == 0:
            return []
        if k <= 0 or self.lower_bound(mask) > k or self.failed.get(mask, -1) >= k:
            return None
        # Branching rule. An odd-degree vertex must be an end of some path, so it is
        # enough to try every path that starts there. With no odd vertex, take the
        # lowest remaining edge: exactly one path contains it.
        deg = [0] * self.n
        mm = mask
        while mm:
            low = mm & -mm
            a, b = self.edges[low.bit_length() - 1]
            deg[a] += 1
            deg[b] += 1
            mm ^= low
        odd = [v for v in range(self.n) if deg[v] & 1]
        if odd:
            v = min(odd, key=lambda x: deg[x])
            options = self.paths_from(v, mask)
        else:
            options = self.paths_through((mask & -mask).bit_length() - 1, mask)
        options.sort(key=lambda p: -bin(p[0]).count("1"))      # long paths first
        for used, seq in options:
            rest = self.decompose(k - 1, mask & ~used)
            if rest is not None:
                return [seq] + rest
        self.failed[mask] = max(self.failed.get(mask, -1), k)
        return None

    def path_number(self):
        """Exact p(G): smallest k with a decomposition, plus that decomposition."""
        k = self.lower_bound(self.full) if self.m else 0
        while True:
            d = self.decompose(k)
            if d is not None:
                return k, d
            k += 1


# ---------------------------------------------------------------- independent check

def check_certificate(n, edges, paths, limit):
    """Recheck a decomposition from scratch, sharing no code with the search:
    every piece is a path (no repeated vertex, consecutive vertices adjacent),
    every edge of G is used exactly once, and there are at most `limit` pieces."""
    want = {frozenset(e) for e in edges}
    seen = set()
    for p in paths:
        if len(p) < 2 or len(set(p)) != len(p):
            return False
        for x, y in zip(p, p[1:]):
            e = frozenset((x, y))
            if e not in want or e in seen:
                return False
            seen.add(e)
    return seen == want and len(paths) <= limit


# ---------------------------------------------------------------- drivers

def verify_line(line):
    """One graph: decide the stronger form, double-check the certificate.
    Returns (n, m, kind, detail)."""
    n, edges = parse_g6(line)
    g = Graph(n, edges)
    m = len(edges)
    if is_odd_semi_clique(n, m):
        # p > floor(n/2) by edge count alone; Gallai's bound still needs a certificate.
        limit = (n + 1) // 2
        d = g.decompose(limit)
        ok = d is not None and check_certificate(n, edges, d, limit)
        return n, m, "semi-clique" if ok else "GALLAI-FAIL", line.strip()
    limit = n // 2 if n > 1 else 0
    d = g.decompose(limit)
    if d is not None and check_certificate(n, edges, d, limit):
        return n, m, "ok", None
    # Would be a counterexample to the Bonamy–Perrett strengthening: get the exact value.
    p, d = g.path_number()
    kind = "BP-FAIL" if p <= (n + 1) // 2 else "GALLAI-FAIL"
    return n, m, kind, f"{line.strip()} p={p} paths={d}"


def report(results, started):
    counts, bad = {}, []
    for n, m, kind, detail in results:
        counts[kind] = counts.get(kind, 0) + 1
        if kind != "ok":
            bad.append((kind, detail))
    total = sum(counts.values())
    print(f"graphs checked: {total}  ({time.time() - started:.1f}s)")
    for kind, c in sorted(counts.items()):
        print(f"  {kind:12s} {c}")
    for kind, detail in bad:
        print(f"  {kind}: {detail}")
    fails = counts.get("BP-FAIL", 0) + counts.get("GALLAI-FAIL", 0)
    print("RESULT:", "no counterexample" if fails == 0 else "COUNTEREXAMPLE FOUND — see above")
    return fails


def worker(args):
    n, res, mod = args
    proc = subprocess.run(["geng", "-cq", str(n), f"{res}/{mod}"],
                          capture_output=True, text=True, check=True)
    return [verify_line(l) for l in proc.stdout.splitlines() if l.strip()]


def main():
    if len(sys.argv) < 2:
        print(__doc__)
        return 2
    mode = sys.argv[1]
    started = time.time()
    if mode == "exact":
        hist = {}
        for line in sys.stdin:
            if not line.strip():
                continue
            n, edges = parse_g6(line)
            p, d = Graph(n, edges).path_number()
            assert check_certificate(n, edges, d, p)
            hist[(n, p)] = hist.get((n, p), 0) + 1
            if p > n // 2:
                print(f"  p={p} > floor(n/2): {line.strip()}  m={len(edges)}  paths={d}")
        for (n, p), c in sorted(hist.items()):
            print(f"n={n} p={p}: {c} graphs")
        print(f"({time.time() - started:.1f}s)")
        return 0
    if mode == "verify":
        return 1 if report((verify_line(l) for l in sys.stdin if l.strip()), started) else 0
    if mode == "run":
        n = int(sys.argv[2])
        jobs = int(sys.argv[sys.argv.index("--jobs") + 1]) if "--jobs" in sys.argv else 8
        mod = jobs * 8                                  # small slices balance load
        with Pool(jobs) as pool:
            results = [r for chunk in pool.imap_unordered(worker, [(n, r, mod) for r in range(mod)])
                       for r in chunk]
        return 1 if report(results, started) else 0
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main())
