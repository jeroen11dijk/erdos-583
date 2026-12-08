"""Exactness at a cut vertex: p(B ∪ R) = odd/2 + c_v(B) + c_v(R) iff D_B ≤ deg_R v + ε and
D_R ≤ deg_B v + ε, with D the least ends at v reaching the cost and ε = [deg v odd]. Also checks
that every rooted profile x(t) is non-increasing. Proved in Lean: Gallai.Sep.pathNumber_eq_iff.

    python3 cut_exact.py outerplanar-*.tsv
"""
import sys
sys.path.insert(0, __import__('os').path.dirname(__file__))
import networkx as nx
from blocks import side_profile
tot = agree = mono_bad = 0
for path in sys.argv[1:]:
    for line in open(path):
        g6, _m, p = line.split("\t"); p = int(p)
        g = nx.from_graph6_bytes(g6.encode())
        odd = sum(1 for x in g if g.degree(x) % 2)
        for v in nx.articulation_points(g):
            comps = list(nx.connected_components(g.subgraph(set(g) - {v})))
            sides = [comps[0] | {v}, set(g) - comps[0]]
            info = []
            for s in sides:
                sub = g.subgraph(s)
                prof = side_profile(g, s, v)
                oi = sum(1 for x in s if x != v and g.degree(x) % 2)
                x = {t: m - (oi + t) // 2 for t, m in prof.items()}
                ts = sorted(x)
                if any(x[a] < x[b] for a, b in zip(ts, ts[1:])): mono_bad += 1
                c = min(x.values()); D = min(t for t in x if x[t] == c)
                info.append((c, D, sub.degree(v)))
            (cB, DB, dB), (cR, DR, dR) = info
            eps = g.degree(v) % 2
            tight = p == odd // 2 + cB + cR
            cond = DB <= dR + eps and DR <= dB + eps
            tot += 1; agree += tight == cond
            if tight != cond: print("DISAGREE", g6, v, info, p)
print("splits", tot, "agree", agree, "nonmonotone profiles", mono_bad)
