# Gallai in Lean — roadmap

Lean 4 v4.36.0 + Mathlib v4.36.0 (pinned in `lean-toolchain` / `lakefile.toml`).
Setup on the home NixOS box: `elan` from nixpkgs (`nix profile add nixpkgs#elan`). Its
toolchains are patchelf'd, so no nix-ld is needed. Prebuilt Mathlib: `lake exe cache get`.
Check one file in ~7 s: `lake env lean Gallai/Cactus.lean`. Everything: `lake build`.
Check that nothing hides a sorry: `#print axioms <theorem>` should list only
`propext, Classical.choice, Quot.sound`.

Paper proof followed: vault `Areas/Algorithmics/Graph theory/Proofs/Cactus theorem.md`.

## Done: the cactus theorem, no sorry anywhere (2026-12-02)

`Gallai.pathNumber_cactus`: for a cactus `G` that is not a single cycle,
`pathNumber G = oddCount G / 2 + hangingCount G`.
`Gallai.pathNumber_cactus_le_half`: so `pathNumber G ≤ n / 2` (Gallai holds for cacti).

| file | what |
|---|---|
| `Decomposition.lean` | path decompositions, `pathNumber`, path-end counting; **p ≥ odd/2 for all graphs** |
| `Cycles.lean` | path edge counts at a vertex; **no path contains a whole cycle** |
| `Forest.lean` | **forests: p = odd/2** (leaf-to-leaf path, delete, recurse) |
| `Cactus.lean` | definitions (cycle sets, cactus, hanging); **lower bound odd/2 + h ≤ p** |
| `Transitions.lean` | **transition theorem** (any graph): pairings at vertices with ≥ 2 breaks per cycle give a decomposition into (unpaired ends)/2 paths |
| `FreeBreak.lean` | free-break lemma: pair across classes of size ≤ 2, leave ≤ #s mod 2 |
| `CactusUpper.lean` | cactus pairings, two breaks per cycle, ≤ odd + 2h unpaired ends; **upper bound, theorem, corollary** |
| `Examples.lean` | sanity: the triangle is a cycle set; the 5-vertex path has p = 1 |
| `PathsCycles.lean` | paths-and-cycles decompositions, `pcNumber ≤ pathNumber`, `odd/2 ≤ pcNumber`, sharpness of Lovász with ≤ 1 even vertex, `sigma`, base case |
| `ListPieces.lean` | pieces as vertex lists (`LDecomp`), conversion to `PCDecomposition` via `Walk.ofSupport`; odd vertices are path ends |
| `Reroute.lean` | Lovász rerouting, one piece (`newOpen`: reverse the part before/after `x`, or extend/close at `x`) |
| `RerouteGlobal.lean` | **rerouting lemma** `LDecomp.reroute` (H' = closure under "vertex before x", counting for disjointness) |
| `LovaszPivot.lean` | delete the edges from `x` to its even neighbours: degrees, `|E|`, `σ` |
| `LovaszPendant.lean` | case A helpers: drop a pendant edge; move a decomposition from `Option V` back to `V` |
| `Lovasz.lean` | **Lovász 1968**: `lovasz` (≤ ⌊n/2⌋), `lovasz_sigma` (≤ σ/2), `pcNumber_eq_of_one_even` |
| `LovaszPaths.lean` | **Lovász Theorem 2**: `lovasz_paths` (≤ u/2 + g − 1 paths when g ≥ 1), `pathNumber_le_card_sub_one` (≤ n − 1 paths, any graph) |
| `Converse.lean` | **converse** (any graph): every decomposition comes from pairings with ≥ 2 breaks per cycle and ≤ 2 unpaired ends per path. `pathNumber_isLeast`: p(G) = least (unpaired ends)/2 over such pairings |

## Done: p(G) as a pairing problem (2026-12-02)

`Gallai.pathNumber_isLeast G : IsLeast {k | ∃ T : Transitions G, T.TwoBreaks ∧ T.freeCount / 2 = k} (pathNumber G)`.
Gallai's conjecture is therefore equivalent to: every connected graph on n vertices has
pairings at its vertices with two breaks on every cycle and at most 2⌈n/2⌉ unpaired ends.
Proof of the converse half: pair the two path edges at each inner vertex (`ofDecomposition`).
A cycle with ≤ 1 break, started at that break, has every consecutive edge pair on one path
(`edges_of_link`), so one path holds the whole cycle (`not_contains_cycle`).

Design notes:
- The upper bound went through a general **transition theorem**, by induction on edges
  (delete an edge at an unpaired end, recurse, reattach). This replaced the split-graph plan:
  no route-following and no auxiliary graph.
- In Lean the lower bound needs no "not a single cycle" condition.

## Done: Lovász 1968, no sorry (2026-12-02)

`Gallai.lovasz G : pcNumber G ≤ Fintype.card V / 2`: every graph splits into at most ⌊n/2⌋
paths and cycles. Stronger: `lovasz_sigma` (≤ σ/2, σ = non-isolated vertices).
`pcNumber_eq_of_one_even`: with at most one even vertex, exactly ⌊n/2⌋.
`pathNumber_le_of_one_even`: **Gallai holds for every graph with at most one even vertex**
(connected or not): no room for cycles, so the pieces are all paths.

Source: Lovász, "On covering of graphs", Tihany 1966 / Academic Press 1968, Theorem 1,
pp. 231–234. The scan is at `~/Documents/erdos/lovasz-1968-covering.pdf`, gitignored because
it is copyrighted. Paper proof: vault `Proofs/Lovász paths and cycles.md`.

Differences from the paper (all simplifications for Lean):
- **Pieces as vertex lists** (`LDecomp`), converted to walks only once at the end. Cutting and
  re-gluing paths is list surgery.
- **Rerouting without chains.** Lovász indexes chains `a_{i,μ}` and proves them distinct. Here
  `H'` is the closure of the removed neighbours under `pred` ("vertex just before x"). Only
  injectivity of `pred` is needed, never termination. Disjointness of the new pieces follows
  from counting: a covering edge list of length |E| has no repeats.
- **Case A by a pendant, not a subdivision.** Lovász subdivides `xz` by `y` and later contracts.
  We hang `none — some z` on `Option V`; pivoting at `x` then deletes exactly `xz`, so the
  induction runs on the same graph `G − xz + zy`. Afterwards we only drop the pendant edge from
  the path that ends there.
- Induction on `λ = 2|E| − σ` over all vertex types in one universe (case A changes the type).

**Theorem 2, also done (2026-12-02, `LovaszPaths.lean`):** `lovasz_paths`: with `u` odd and
`g ≥ 1` even vertices, at most `u/2 + g − 1` paths. `pathNumber_le_card_sub_one`: every graph
is at most `n − 1` paths. Lovász hangs pendants on all but one even vertex at once. Here we hang
them one at a time (induction on `g`). Base `g = 1`: Theorem 1's `⌊n/2⌋ = u/2` pieces leave no
room for a cycle. Step: recurse on `pend G z` for an even `z`, then drop the pendant
(`dropPendant` and `ofMapSome` now also report that each piece keeps its open/closed flag).

## Literature context (laptop-session check, 2026-12-02; not yet verified first-hand)
- Computation to n = 11 is published: "On Computing the Path Number of a Graph" (ENTCS 2019,
  ILP) covers all graphs with ≤ 11 vertices, bipartite graphs ≤ 16, regular graphs ≤ 14. The
  ⌈n/2⌉ form to n = 11 is also on the Erdős #583 forum (Aug 2026) and in
  github.com/Darrenus/erdos583-gallai (n = 12 running). Possibly new on our side: the ⌊n/2⌋ /
  semi-clique form and the Eulerian n = 12/13 runs.
- Zhang–Liu–Hong, arXiv:2611.21673: ⌊n/2⌋ for connected K5-minor-free graphs except K3 and
  K5 − e. With Bonamy–Perrett (max degree ≤ 5), any counterexample has a K5 minor and a vertex of
  degree ≥ 6.
- No Lean formalisation of Lovász 1968 was found.

## Next ideas
- ~~Converse of the transition theorem~~: done, `Converse.lean`.
- State Gallai's conjecture itself in Lean (connected `G` → `pathNumber G ≤ (n+1)/2`), and
  prove its equivalence with the pairing form as a one-liner from `pathNumber_isLeast`.
- Beyond cacti (handover question): the transition theorem applies to every graph, so
  "find pairings with two breaks per cycle and few unpaired ends" is the general tool.
- ~~Lovász 1968~~: done, `Lovasz.lean`, including Gallai with ≤ 1 even vertex. Theorem 2
  done too (`LovaszPaths.lean`). Next: Pyber 1996 (even-degree vertices induce a forest).
- Small exhaustive results (n ≤ 11 runs) are too big for `decide`. Individual
  certificates (a given graph's decomposition) can be checked by kernel computation.

## Housekeeping
- Mathlib files are in the new module system; ours aren't (warnings only). Switch with
  `module` + `public import` once the API settles.
- `FreeBreak.lean` imports `Mathlib.Tactic` (slow first build); could be trimmed.
