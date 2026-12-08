"""Test the rooted Gallai bound: for a connected graph G and a vertex v,

    c_v(G) = min over t of  m(t) - (odd vertices other than v + t) / 2   <=   floor(e_in / 2),

where m(t) is the fewest paths with exactly t ends at v and e_in counts the even-degree vertices
other than v. Reads graph6 on stdin (geng -c n), prints every violation and a summary of the
slack floor(e_in/2) - c_v, and of the least t achieving the cost.

    geng -cq 6 | python3 rooted_gallai.py
"""

import collections
import sys

import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher

from blocks import profile


def orbits(g):
    orb = {}
    for a in GraphMatcher(g, g).isomorphisms_iter():
        for x in g:
            orb.setdefault(x, set()).add(a[x])
    return {min(o) for o in orb.values()}


def main():
    slack = collections.Counter()
    tmin = collections.Counter()
    bad = 0
    for line in sys.stdin:
        g6 = line.strip()
        g = nx.from_graph6_bytes(g6.encode())
        n = g.number_of_nodes()
        edges = list(g.edges())
        for v in sorted(orbits(g)):
            prof = {k[0]: r for k, r in profile(n, edges, [v]).items()}
            oi = sum(1 for x in g if x != v and g.degree(x) % 2)
            ein = sum(1 for x in g if x != v and g.degree(x) % 2 == 0)
            x = {t: prof[t] - (oi + t) // 2 for t in prof}
            c = min(x.values())
            s = ein // 2 - c
            slack[s] += 1
            # least t reaching the bound floor(e_in/2) (not only the cost)
            tb = min(t for t in x if x[t] <= ein // 2) if s >= 0 else None
            tmin[(g.degree(v) % 2, tb)] += 1
            if tb is not None and tb > 2 - g.degree(v) % 2:
                print("LARGE_T", g6, v, g.degree(v), sorted(d for _, d in g.degree()),
                      dict(sorted(x.items())), ein, flush=True)
            if s < 0:
                bad += 1
                print("VIOLATION", g6, v, g.degree(v), dict(sorted(x.items())), ein, flush=True)
    print("slack", dict(sorted(slack.items())))
    print("(deg v mod 2, least t within bound)", dict(sorted(tmin.items(), key=str)))
    print("violations", bad)


if __name__ == "__main__":
    main()
