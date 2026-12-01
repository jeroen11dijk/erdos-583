"""How many graphs do known theorems already settle, so a search can skip them?

E-subgraph = subgraph induced by the even-degree vertices.
  Pyber (1996): Gallai holds if the E-subgraph is a forest (every cycle has an odd vertex).
  Bonamy–Perrett (2019): Gallai holds if maximum degree <= 5.
A graph passing neither filter is one a brute-force search still has to examine.

    geng -cq 9 | python3 filters.py
"""
import sys

from gallai import parse_g6


def e_subgraph_is_forest(n, edges, deg):
    even = [deg[v] % 2 == 0 for v in range(n)]
    parent = list(range(n))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for a, b in edges:
        if even[a] and even[b]:
            ra, rb = find(a), find(b)
            if ra == rb:
                return False          # closing a cycle of even vertices
            parent[ra] = rb
    return True


def main():
    total = forest = lowdeg = either = 0
    for line in sys.stdin:
        if not line.strip():
            continue
        n, edges = parse_g6(line)
        deg = [0] * n
        for a, b in edges:
            deg[a] += 1
            deg[b] += 1
        f = e_subgraph_is_forest(n, edges, deg)
        d = max(deg) <= 5
        total += 1
        forest += f
        lowdeg += d
        either += f or d
    print(f"graphs {total}: E-subgraph forest {forest} ({100*forest/total:.1f}%), "
          f"max degree <= 5 {lowdeg} ({100*lowdeg/total:.1f}%), "
          f"settled by either {either} ({100*either/total:.1f}%), left {total-either}")


if __name__ == "__main__":
    main()
