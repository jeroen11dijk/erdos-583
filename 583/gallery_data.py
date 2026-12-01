"""Emit JSON for the explainer: every connected graph n<=6 plus the n=7 extremal ones,
with exact path number, the lower bounds, and an optimal decomposition.

    nix shell nixpkgs#nauty -c python3 gallery_data.py > gallery.json
"""
import json
import subprocess
import sys

from gallai import Graph, check_certificate, is_odd_semi_clique, parse_g6

out = []
for n in range(2, 8):
    lines = subprocess.run(["geng", "-cq", str(n)], capture_output=True, text=True).stdout.split()
    for g6 in lines:
        nn, edges = parse_g6(g6)
        if n == 7 and not is_odd_semi_clique(nn, len(edges)):
            continue
        g = Graph(nn, edges)
        p, d = g.path_number()
        assert check_certificate(nn, edges, d, p)
        deg = [0] * nn
        for a, b in edges:
            deg[a] += 1
            deg[b] += 1
        odd = sum(x & 1 for x in deg)
        out.append({"g6": g6, "n": nn, "edges": edges, "p": p, "paths": d,
                    "odd": odd, "lbOdd": odd // 2, "lbEdge": -(-len(edges) // (nn - 1)),
                    "semi": is_odd_semi_clique(nn, len(edges))})
json.dump(out, sys.stdout, separators=(",", ":"))
