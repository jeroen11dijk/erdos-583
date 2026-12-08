"""Check p(G + L leaves at v) = ceil((oi + L) / 2) + c_v(G) for L in {deg v, deg v + 1}, where oi
counts the odd vertices other than v and c_v is the rooted cost (rooted_gallai.py).

    geng -cq 6 | python3 leaf_identity.py
"""
import sys
sys.path.insert(0, __import__('os').path.dirname(__file__))
import networkx as nx
from blocks import profile
bad = tot = 0
for line in sys.stdin:
    g = nx.from_graph6_bytes(line.strip().encode()); n = g.number_of_nodes(); E = list(g.edges())
    for v in g:
        prof = {k[0]: r for k, r in profile(n, E, [v]).items()}
        oi = sum(1 for x in g if x != v and g.degree(x) % 2)
        c = min(prof[t] - (oi + t) // 2 for t in prof)
        for L in (g.degree(v), g.degree(v) + 1):
            E2 = E + [(v, n + i) for i in range(L)]
            p = profile(n + L, E2, [])[()]
            tot += 1
            if p != (oi + L + 1) // 2 + c:
                bad += 1; print("BAD", line.strip(), v, L, p, oi, c)
print("checked", tot, "bad", bad)
